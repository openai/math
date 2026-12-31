module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Potential
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Law
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Move
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Packets of samples

Two abstract tests suffice. The signed test controls linear outputs
(the field defect and shear); the full test controls quadratic outputs
(especially the corrected force). In both cases the hypothesis on the
samples involves jets, at arbitrary small transverse offsets.

Here also pointwise geometry of sites and Lipschitz bound for jets.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

set_option genSizeOf false
set_option genInjectivity false
noncomputable section
set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
  SmoothBranching.Ultra.VPrice

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open _root_.Set _root_.Filter SmoothBranching.Ultra SmoothBranching.Stat MeasureTheory SmoothBranching.Coord Radial
open SmoothBranching.Geometry.Kernel SmoothBranching.Geometry.Kernel.Hue

variable [Freq]

/-!
## Color toolkit

We use SmoothBranching's calculus of moment estimates
(`SmoothBranching.Geometry.Kernel.Color`) with the subpower budget
and primitives of unit weight. We give some wrappers.
-/

/-- Palette data: moment, and primitives whose pair products have
vanishing moment. -/
structure Box where
  moment : Hy Tap
  mass : moment.mass ≲ₛ 1
  prim : Hy (Ω → ℝ) → Prop
  one : prim (fun _ => 1)
  bound {f : Hy (Ω → ℝ)} : prim f → ∀ i : Hy Ω, f i ≲ₛ 1
  pair {f g : Hy (Ω → ℝ)} : prim f → prim g →
    moment.act (fun i => f i * g i) ≺ₛ 1

def Box.palette (P : Box) : Palette where
  B := subpow
  moment := P.moment
  mass := P.mass
  prim a f := @a = (fun [UIdx] => 1) ∧ P.prim f
  one := ⟨rfl, P.one⟩
  bound := by
    rintro a f ⟨e, h⟩ i
    change @a = _ at e
    subst a
    vgrow [P.bound h i]
  isotropic := by
    rintro a b f g ⟨e₁, hf⟩ ⟨e₂, hg⟩
    change @a = _ at e₁
    change @b = _ at e₂
    subst a b
    vgrow [P.pair hf hg]

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Box} {a b : Hy ℝ} {c d : Hue}
  {f g : Hy (Ω → E)} {r s : Hy (Ω → ℝ)}

/-- Array color at weight a. In particular bound ≲ₛ a; 'steady'
means little variation between samples; 'linear' means generated
linearly by primitives; 'weak' means vanishing moment. -/
def Paint (P : Box) (c : Hue) (a : Hy ℝ) :=
  @Color E _ _ P.palette c a

abbrev Tone (P : Box) (c : Hue) := @Paint _ E _ _ P c 1

namespace Paint

lemma bound (hf : Paint P c a f) (i : Hy Ω) : ‖f i‖ ≲ₛ a := Color.bound hf i

lemma relax (hf : Paint P c a f) (h : c ≤ d := by decide) :
    Paint P d a f :=
  Color.relax hf h

lemma mono (hf : Paint P c a f) (h : a ≲ₛ b) : Paint P c b f :=
  Color.mono hf h

lemma moment (hf : Tone P weak f) : ‖P.moment.act f‖ ≺ₛ 1 := by
  have h := Color.moment hf
  change ‖P.moment.act f‖ ≺₀[subpow] 1 at h
  ugrow [h]

lemma prim (h : P.prim r) : Tone P linear r :=
  Color.of_prim ⟨rfl, h⟩

lemma congr (hf : Paint P c a f) (e : ∀ i : Hy Ω, Ev (f i = g i)) :
    Paint P c a g :=
  Color.congr hf e

lemma of_little (h : ∀ i : Hy Ω, ‖f i‖ ≺ₛ a) : Paint P c a f :=
  Color.of_little fun i => (h i).little

lemma small (hf : Paint P c a f) (h : a ≺ₛ b) : Paint P d b f :=
  of_little fun i => by ugrow [hf.bound i, h]

lemma of_bound (h : ∀ i : Hy Ω, ‖f i‖ ≲ₛ a) : Paint P rough a f :=
  Color.of_rough h

lemma const {x : Hy E} (h : ‖x‖ ≲ₛ a) : Paint P steady a (fun _ => x) :=
  Color.const h

lemma real {x : Hy ℝ} (h : x ≲ₛ a) : Paint P steady a (fun _ => x) :=
  const (by vgrow [h])

lemma zero : Paint P c a (fun _ => (0 : E)) :=
  Color.zero

lemma add (hf : Paint P c a f) (hg : Paint P c a g) :
    Paint P c a (fun i => f i + g i) :=
  Color.add hf hg

lemma neg (hf : Paint P c a f) :
    Paint P c a (fun i => - f i) :=
  Color.neg hf

lemma sub (hf : Paint P c a f) (hg : Paint P c a g) :
    Paint P c a (fun i => f i - g i) :=
  Color.sub hf hg

variable {ι : Type} [Fintype ι]

lemma sum {F : Hy (Ω → ι → E)} (h : ∀ j, Paint P c a (fun i => F i j)) :
    Paint P c a (fun i => ∑ j, F i j) :=
  Color.sum _ _ fun j _ => h j

lemma map (hf : Paint P c a f) (C : E →L[ℝ] F) :
    Paint P c a (fun i => C (f i)) :=
  Color.map C hf

lemma prod {g : Hy (Ω → F)} (hf : Paint P c a f) (hg : Paint P c a g) :
    Paint P c a (fun i => (f i, g i)) := by
  simpa using (hf.map (ContinuousLinearMap.inl ℝ E F)).add
    (hg.map (ContinuousLinearMap.inr ℝ E F))

private lemma pi {g : Hy (Ω → ι → E)} (h : ∀ j, Paint P c a (fun i => g i j)) :
    Paint P c a g := by
  classical
  exact (sum fun j => (h j).map (ContinuousLinearMap.single ℝ (fun _ : ι => E) j)).congr
    fun i => .of_forall (Finset.univ_sum_single (g i))

lemma proj {g : Hy (Ω → ι → E)} (h : Paint P c a g) (j : ι) :
    Paint P c a (fun i => g i j) :=
  h.map (ContinuousLinearMap.proj j)

variable {κ : Type} [Fintype κ] {m : Hy (Ω → Matrix ι κ ℝ)}

lemma mat (h : ∀ j k, Paint P c a (fun i => m i j k)) :
    Paint P c a m :=
  pi (fun j => pi (h j))

lemma entry (h : Paint P c a m) (j : ι) (k : κ) :
    Paint P c a (fun i => m i j k) :=
  proj (proj h j) k

lemma smul (hr : Tone P c r) (hf : Tone P d f) :
    Tone P (c.product d) (fun i => r i • f i) := by
  simpa only [mul_one] using! Color.smul hr hf

lemma mul (hr : Paint P c a r) (hs : Paint P d b s) :
    Paint P (c.product d) (a * b) (fun i => r i * s i) :=
  Color.smul hr hs

lemma mulL (hr : Tone P c r) (hs : Paint P d b s) :
    Paint P (c.product d) b (fun i => r i * s i) := by
  simpa only [one_mul] using hr.mul hs

lemma mulR (hr : Paint P c a r) (hs : Tone P d s) :
    Paint P (c.product d) a (fun i => r i * s i) := by
  simpa only [mul_one] using hr.mul hs

lemma half (hr : Paint P c a r) :
    Paint P c a (fun i => r i / 2) :=
  (hr.map (ContinuousLinearMap.lsmul ℝ ℝ ((2 : ℝ)⁻¹))).congr fun i =>
    .of_forall (by intro; change 2⁻¹ * r i = _; ring)

lemma steady_apply {C : Hy (Ω → E →L[ℝ] F)}
    (h : Tone P steady C) (hf : Paint P c a f) :
    Paint P c a (fun i => C i (f i)) := by
  have := Color.bilin_steady (ContinuousLinearMap.apply ℝ F).flip h hf
  rw [show (fun [UIdx] => 1 * a) = @a by simp] at this
  exact this

end Paint

end

/-- All samples have standard part x, varying by only a power-saving
amount between samples. -/
structure Flat {E : Type} [NormedAddCommGroup E] (x : E) (f : Hy (Ω → E)) : Prop where
  near (i : Hy Ω) : Near (𝓝 x) (f i)
  diff (i j : Hy Ω) : ‖f i - f j‖ ≺ₛ 1

namespace Flat

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x : E} {f g : Hy (Ω → E)}

lemma prod {y : F} {g : Hy (Ω → F)} (hf : Flat x f) (hg : Flat y g) :
    Flat (x, y) (fun i => (f i, g i)) where
  near i := (hf.near i).prodMk (hg.near i)
  diff i j := by
    change ‖(f i - f j, g i - g j)‖ ≺ₛ 1
    vgrow [hf.diff i j, hg.diff i j]

private lemma close (hf : Flat x f) (h : ∀ i : Hy Ω, ‖g i - f i‖ ≺ₛ 1) :
    Flat x g where
  near i := near_sub (hf.near i) (h i).strict
  diff i j := by
    have e : Ev (g i - g j = (g i - f i) + (f i - f j) - (g j - f j)) :=
      .of_forall (by intro; abel)
    vgrow [h i, hf.diff i j, h j, e]

variable [NormedSpace ℝ E] {P : Box}

lemma tone (hf : Flat x f) : Tone P steady f :=
  Color.of_steady (fun i => subpow.of_bound (near_finite (hf.near i))) (hf.diff · · |>.little)

variable [NormedSpace ℝ F]

variable {Φ : E → F}

omit [Freq] in
lemma lip {u v : Hy E} (h : ContDiffAt ℝ ∞ Φ x)
    (hu : Near (𝓝 x) u) (hv : Near (𝓝 x) v) :
    ‖Φ u - Φ v‖ ≲ ‖u - v‖ := by
  obtain ⟨K, s, hs, hK⟩ := (h.of_le dc1).exists_lipschitzOnWith
  have he : Ev (‖Φ u - Φ v‖ ≤ (K : ℝ) * ‖u - v‖) :=
    ((hu.mem hs).and (hv.mem hs)).mono fun h => by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hK.dist_le_mul _ h.1 _ h.2
  ugrow [he]

lemma map (hf : Flat x f) (h : ContDiffAt ℝ ∞ Φ x) :
    Flat (Φ x) (fun i => Φ (f i)) where
  near i := (hf.near i).map h.continuousAt
  diff i j := by ugrow [hf.diff i j, lip h (hf.near i) (hf.near j)]

end Flat

/-! ## Packet definitions -/

open SmoothBranching.Stat.Freq (N)
local notation "R" => N ^ (-0.4 : ℝ)

variable {U : Set (V 3)} {g : G} {a : Hy G}
  {x : Hy X} {s : Hy State} {w : Hy Plane}
  {o : State} {z : Hy (Ω → State)} {P : Box} {α : Hy (Ω → ℝ)}

structure Setup (U : Set (V 3)) (g : G) (a : Hy G) : Prop extends Scene U g a, Law U g a

omit [Freq] in
/-- Good standard point. -/
structure Center (U : Set (V 3)) (g : G) (o : State) : Prop where
  inside : o.1 ∈ plank U
  valid : Valid g o
  nonzero : o.2 0 0 ≠ 0

/-- Range of transverse offsets we use. -/
def Allowed (w : Hy Plane) : Prop := ‖w‖ ≲ₛ R

/-- The physical point. -/
def look (s : State) (w : Plane) : X := place s (embed w)

/-- A packet of samples at states z, clustered near o. The
linear-input hypothesis gives colors for the signed first derivatives
of the metric increment, under a fixed palette. -/
structure Signed (U : Set (V 3)) (g : G) (a : Hy G) (o : State) (z : Hy (Ω → State))
    (P : Box) (α : Hy (Ω → ℝ)) : Prop extends Setup U g a, Center U g o where
  site (i : Hy Ω) : Site U a (z i)
  flat : Flat o z
  weight (i : Hy Ω) : α i ≲ₛ 1
  input {w : Hy Plane} : Allowed w → ∀ p j k : Ix, Tone P linear (fun i =>
    α i * jet g a [p] j k (look (z i) w))

abbrev Full (U : Set (V 3)) (g : G) (a : Hy G) (o : State) (z : Hy (Ω → State)) (P : Box) :=
  Signed U g a o z P (fun _ => 1)

omit [Freq] in
lemma look0 (s : State) : look s 0 = s.1 := by rw [look, map_zero, place0]

lemma R_small : R ≺ₛ 1 := by ugrow [Freq.huge.pos, Freq.large]

namespace Allowed

lemma size (hw : Allowed w) : ‖w‖ ≲ₛ R := hw

lemma zero : Allowed 0 :=
  show ‖(0 : Plane)‖ ≲ₛ R by rw [norm_zero]; ugrow []

lemma embed_size (hw : Allowed w) : ‖embed w‖ ≲ₛ R := by vgrow [hw.size]

private lemma embed_flat (hw : Allowed w) : Flat 0 (fun _ => embed w) where
  near _ := near_sub (.const _) (by simp only [sub_zero]; vgrow [hw.embed_size, R_small])
  diff _ _ := by simp only [sub_self, norm_zero]; ugrow []

end Allowed

namespace Setup

variable (H : Setup U g a)
include H

lemma base (hx : Halo U x) : Ev (IsMetricAt ∞ g x) :=
  (hx.mem H.op).mono fun hx => (H.background _ hx).1

lemma metric (hx : Halo U x) : Ev (IsMetricAt ∞ a x) :=
  (H.smooth.and (hx.mem H.op)).mono fun hh => (hh.1 _ hh.2).1

lemma vac (hx : Halo U x) : Ev (ricci a x = 0) :=
  (H.vacuum.and (hx.mem H.op)).mono fun hh => hh.1 _ hh.2

lemma cd (hx : Halo U x) : Ev (ContDiffAt ℝ ∞ (a - g) x) :=
  ((H.metric hx).and (H.base hx)).mono fun h => h.1.contDiffAt.sub h.2.contDiffAt

private lemma center (hs : Site U a s) : ∃ o, Center U g o ∧ Near (𝓝 o) s := by
  obtain ⟨c, -, h⟩ := hs.bound
  have e : Ev (‖s‖ ≤ c) := by simpa using h
  obtain ⟨o, ho⟩ := exists_near_of_norm_le e
  obtain ⟨p, hp, hn⟩ := hs.point.near
  have := ho.fst.unique hn
  subst p
  refine ⟨o, ⟨hp, ?_, ?_⟩, ho⟩
  · have h₁ := ho.fst.map (H.background _ hp).1.contDiffAt.continuousAt
    have h₂ := near_sub h₁ (H.close hs.point).strict
    exact ((h₂.prodMk ho.snd).map_nhds (f := fun q => pull q.1 q.2)
      (by unfold pull; fun_prop)).eq_of_const hs.valid
  · intro hz
    have h₁ := ho.snd.map (entryL 0 0).continuous.continuousAt
    change Near (𝓝 (o.2 0 0)) (s.2 0 0) at h₁
    rw [hz] at h₁
    exact near_zero_iff.mp h₁ hs.nondeg.2

lemma signed (hs : ∀ i : Hy Ω, Site U a (z i))
    (hd : ∀ i j : Hy Ω, ‖z i - z j‖ ≺ₛ 1)
    (ha : ∀ i : Hy Ω, α i ≲ₛ 1)
    (input : ∀ w : Hy Plane, Allowed w → ∀ p j k : Ix, Tone P linear (fun i =>
      α i * jet g a [p] j k (look (z i) w))) :
    ∃ o, Signed U g a o z P α := by
  obtain ⟨o, c, h⟩ := H.center (hs default)
  exact ⟨o, H, c, hs, ⟨fun i => near_sub h (hd i _).strict, hd⟩, ha, input _⟩

private lemma basis_finite (hs : Site U a s) : ‖basis s‖ ≲ 1 := by
  obtain ⟨o, c, h⟩ := H.center hs
  exact near_finite (h.map (basis_cd c.nonzero).continuousAt)

lemma basis_inverse (hs : Site U a s) : ‖(basis s)⁻¹‖ ≲ 1 := by
  obtain ⟨o, c, h⟩ := H.center hs
  exact near_finite (h.map ((basis_cd c.nonzero).matrix_inv (basis_det c.valid)).continuousAt)

lemma offset (hs : Site U a s) (hw : Allowed w) : Offset (basis s *ᵥ embed w) where
  spatial := hs.nz.mono fun h => spatial h _
  size := by mvgrow! [H.basis_finite hs, hw.embed_size]

lemma halo (hs : Site U a s) (hw : Allowed w) : Halo U (look s w) := by
  have h := H.offset hs hw
  exact hs.point.offset h.spatial (h.size.trans_strict R_small).strict

end Setup

omit [Freq] in
lemma site_det (hs : Site U a s) : Ev ((basis s).det ≠ 0) :=
  hs.valid.mono fun h => basis_det h

omit [Freq] in
lemma Center.det (c : Center U g o) : (basis o).det ≠ 0 :=
  basis_det c.valid

namespace Signed

variable (h : Signed U g a o z P α)
include h

lemma bg : IsMetricAt ∞ g o.1 := (h.background _ h.inside).1

lemma spots (hw : Allowed w) (i : Hy Ω) : Halo U (look (z i) w) :=
  h.halo (h.site i) hw

lemma look_flat (hw : Allowed w) : Flat o.1 (fun i => look (z i) w) := by
  rw [← place0 (z := o)]
  exact (h.flat.prod hw.embed_flat).map (place_joint h.nonzero)

lemma bg_flat (hw : Allowed w) : Flat (g o.1) (fun i => g (look (z i) w)) :=
  (h.look_flat hw).map h.bg.contDiffAt

lemma a_flat (hw : Allowed w) : Flat (g o.1) (fun i => a (look (z i) w)) :=
  (h.bg_flat hw).close fun i => h.close (h.spots hw i)

lemma basis_flat : Flat (basis o) (fun i => basis (z i)) :=
  h.flat.map (basis_cd h.nonzero)

end Signed

/-! ## Jet Lipschitz -/

private lemma line_bound {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Hy (E → F)) {x y : Hy E} {M : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ band) →
      Ev (DifferentiableAt ℝ f (x + t • (y - x))) ∧
      ‖fderiv ℝ f (x + t • (y - x)) (y - x)‖ ≲ₛ M) :
    ‖f y - f x‖ ≲ₛ M := by
  have r : Run (fun t => f (x + t • (y - x)))
      (fun t => fderiv ℝ f (x + t • (y - x)) (y - x)) := by
    unfold Run Rate
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    filter_upwards [(h t ht).1] with _ hc
    have hd : HasDerivAt (fun s => x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    exact (hc.hasFDerivAt.comp_hasDerivAt t hd).hasDerivWithinAt
  simpa using r.bound ev_band_zero ev_band_one fun t ht => (h t ht).2

section
variable [UIdx] {a : G} {x : X}

omit [Freq] [UIdx] in
private lemma pds_cd (hc : ContDiffAt ℝ ∞ (a - g) x) (d : List Ix) :
    ContDiffAt ℝ ∞ (pds d (a - g)) x := hc.pds d (WithTop.coe_le_coe.mpr
      (le_top (a := (⊤ : ℕ∞) + d.length)))

lemma jet_cd (hc : ContDiffAt ℝ ∞ (a - g) x) (d : List Ix) (i j : Ix) :
    ContDiffAt ℝ ∞ (jet g a d i j) x :=
  contDiffAt_const.mul ((pds_cd hc d).matrix_elem i j)

private lemma jet_pd (hc : ContDiffAt ℝ ∞ (a - g) x) (hn : N ≠ 0)
    (d : List Ix) (p i j : Ix) :
    pd p (jet g a d i j) x = N * jet g a (p :: d) i j x := by
  unfold jet
  rw [pd_const_mul, pd_matrix_elem ((pds_cd hc d).differentiableAt dnz),
    pds_cons, List.length_cons, pow_succ]
  rw [mul_comm _ N⁻¹, ← mul_assoc N N⁻¹, mul_inv_cancel₀ hn, one_mul, ← mul_assoc]

end

private lemma sum_bound {ι : Type} {M : Hy ℝ} (s : Finset ι) {f : Hy (ι → ℝ)}
    (h : ∀ i, f i ≲ₛ M) :
    ∑ i ∈ s, f i ≲ₛ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; ugrow []
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; ugrow [h i, ih]

namespace Setup

variable (H : Setup U g a)
include H

private lemma fd_jet (hx : Halo U x) (v : Hy X)
    (d : List Ix) (hd : d.length ≤ 2) (i j : Ix) :
    fderiv ℝ (jet g a d i j) x v ≲ₛ N * ‖v‖ := by
  simp only [fderiv_apply_eq_sum_pd, smul_eq_mul]
  refine sum_bound _ fun p => ?_
  have e := ((H.cd hx).and Freq.large.nz).mono fun h => jet_pd h.1 h.2 d p i j
  have hv : |v p| ≲ ‖v‖ := by mvgrow! []
  ugrow [hv, e, H.bound (p :: d) (Nat.add_le_add_right hd 1) i j hx]

private lemma lip {y : Hy X} (hx : Halo U x) (hy : Halo U y) (hd : ‖y - x‖ ≺ 1)
    (d : List Ix) (hlen : d.length ≤ 2) (i j : Ix) :
    jet g a d i j y - jet g a d i j x ≲ₛ N * ‖y - x‖ := by
  suffices ‖jet g a d i j y - jet g a d i j x‖ ≲ₛ N * ‖y - x‖ by vgrow [this]
  refine line_bound _ fun t ht => ?_
  have hu := hx.segment (by simpa using hy.time) hd ht
  exact ⟨(H.cd hu).mono fun h => (jet_cd h d i j).differentiableAt dnz, by
    vgrow [H.fd_jet hu (y - x) d hlen i j]⟩

lemma gap {y : Hy X} (hx : Halo U x) (hy : Halo U y) (hd : ‖y - x‖ ≺ₛ N⁻¹)
    (d : List Ix) (hlen : d.length ≤ 2) (i j : Ix) :
    jet g a d i j y - jet g a d i j x ≺ₛ 1 := by
  have h : ‖y - x‖ ≺ 1 := by ugrow [hd, Freq.large]
  ugrow [hd, H.lip hx hy h d hlen i j, Freq.large]

lemma basis_lip {s' : Hy State} (hs : Site U a s) (hd : ‖s' - s‖ ≺ 1) :
    ‖basis s' - basis s‖ ≲ₛ ‖s' - s‖ := by
  obtain ⟨o, c, h⟩ := H.center hs
  exact subpow.of_bound (Flat.lip (basis_cd c.nonzero) (near_sub h hd) h)

end Setup

/-! ## Removing jet scaling -/

section
variable [UIdx] (a : G) (x : X)

private lemma jet0 (hn : N ≠ 0) (i j : Ix) :
    N⁻¹ * jet g a [] i j x = (a - g) x i j := by
  rw [jet, List.length_nil, pow_zero, mul_one, inv_mul_cancel_left₀ hn]
  rfl

private lemma jet1 (hn : N ≠ 0) (p i j : Ix) :
    jet g a [p] i j x = pd p (a - g) x i j := by
  rw [jet, List.length_singleton, pow_one, mul_inv_cancel₀ hn, one_mul]
  rfl

private lemma jet2 (hn : N ≠ 0) (q p i j : Ix) :
    N * jet g a [q, p] i j x = pd q (pd p (a - g)) x i j := by
  rw [jet, List.length_cons, List.length_singleton, pow_succ, pow_one, ← mul_assoc N N⁻¹,
    mul_inv_cancel₀ hn, one_mul, mul_inv_cancel_left₀ hn]
  rfl

end

lemma Signed.one (h : Signed U g a o z P α) (hw : Allowed w) (p i j : Ix) :
    Tone P linear (fun n => α n * pd p (a - g) (look (z n) w) i j) :=
  (h.input hw p i j).congr fun _ => Freq.large.nz.mono fun hn => by rw [jet1 _ _ hn]

lemma Setup.small0 (H : Setup U g a) (hx : Halo U x) (i j : Ix) :
    (a - g) x i j ≲ₛ N⁻¹ := by
  have e := Freq.large.nz.mono fun hn => jet0 (g := g) a x hn i j
  ugrow [e, H.bound [] (Nat.zero_le _) i j hx]

lemma Full.first (h : Full U g a o z P) (hw : Allowed w) (p i j : Ix) :
    Tone P linear (fun n => pd p (a - g) (look (z n) w) i j) := by
  simpa only [one_mul] using h.one hw p i j

lemma allowed_small (hw : ‖w‖ ≲ₛ N⁻¹ ^ 3) : Allowed w :=
  hw.trans (by ugrow [Freq.large, Freq.huge.pos])

private lemma Setup.gap2 (H : Setup U g a) {y : Hy X}
    (hx : Halo U x) (hy : Halo U y) (hd : ‖y - x‖ ≲ₛ N⁻¹ ^ 3) (q p i j : Ix) :
    ‖pd q (pd p (a - g)) y i j - pd q (pd p (a - g)) x i j‖ ≺ₛ 1 := by
  have h : ‖y - x‖ ≺ 1 := by ugrow [hd, Freq.large]
  have e : Ev (N * (jet g a [q, p] i j y - jet g a [q, p] i j x) =
      pd q (pd p (a - g)) y i j - pd q (pd p (a - g)) x i j) :=
    Freq.large.nz.mono fun hn => by rw [mul_sub, jet2 _ _ hn, jet2 _ _ hn]
  vgrow [e, hd, H.lip hx hy h [q, p] (Nat.le_refl _) i j, Freq.large]

lemma Signed.gap_two (h : Signed U g a o z P α) (hw : ‖w‖ ≲ₛ N⁻¹ ^ 3) (q p i j : Ix) :
    Tone P linear (fun n =>
      pd q (pd p (a - g)) (look (z n) w) i j -
      pd q (pd p (a - g)) (look (z n) 0) i j) := by
  refine .of_little fun n =>
    h.gap2 (h.spots .zero n) (h.spots (allowed_small hw) n) ?_ q p i j
  simp only [look0]
  change ‖(z n).1 + basis (z n) *ᵥ embed w - (z n).1‖ ≲ₛ N⁻¹ ^ 3
  simp only [add_sub_cancel_left]
  mvgrow! [hw, h.basis_finite (h.site n)]

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel
