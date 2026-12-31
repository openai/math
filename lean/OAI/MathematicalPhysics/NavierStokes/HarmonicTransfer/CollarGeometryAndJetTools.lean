module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.Continuation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Chart.Tangent
public import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Periodic
import OAI.LinearAlgebra.CrossProduct.Adjugate
import OAI.Analysis.AsymptoticField.MixedJet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates


open OAI.Analysis AsymptoticField.SeparatedParameters
open OAI.LinearAlgebra.CrossProduct
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.EmissionCurve.Shoal
open AsymptoticField Set Filter LayerPotential FiberEquations
open FiberEquations.Column (reach reach_pos reach_lt_one)
open Gap (label coord)
open scoped Matrix Topology FastCol

/-! ## Geometry of chords and clearances -/

section

lemma base_pos : 0 < base := Real.exp_pos _
lemma base_lt : base < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
lemma reach_lt : reach < base := Real.exp_lt_exp.mpr (by norm_num)

variable [Scale] [EmissionCurve]

private lemma boundary_eq (z : Coord) : boundary z = MovingLoop.rev z.2 (pos z.1) := by
  change MovingLoop.rev z.2 (meridian z.1 0) = _
  rw [meridian, zero_smul, add_zero]

variable [Params] [Props]

lemma periods_pos : 0 < periods.1 ∧ 0 < periods.2 :=
  ⟨per_pos, two_mul_cpi_pos⟩

lemma regular_boundary : Regular boundary :=
  Track.reg.after (Gap.regular_coord.after <| RegularOn.id.prod (.const 0))

lemma chart_like {z w} (hl : Gap.Like per z w) {h : 𝓡} (hh : ‖h‖ < reach) :
    chart (coord z h) = chart (coord w h) :=
  have h1 := hh.trans reach_lt_one
  (Track.eq_iff h1 h1).mpr ⟨hl, rfl⟩

lemma per_boundary : Per periods boundary :=
  have h0 : ‖(0 : 𝓡)‖ < reach := by simpa using reach_pos
  per_iff.mpr ⟨fun _ _ => chart_like (.meridian per_pos ..) h0,
    fun _ _ => chart_like (.turn ..) h0⟩

lemma k_boundary : KSet (range boundary) :=
  per_boundary.kset_range regular_boundary.ni periods_pos

lemma domain_open : IsOpen domain := k_boundary.isClosed.isOpen_compl

omit [Params] [Props] in
lemma domain_pos {p} (hp : p ∈ domain) (z) : 0 < ‖p - boundary z‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hp ⟨_, h.symm⟩)

lemma nearest (p : AsymptoticVector3) : ∃ z, ∀ w, ‖p - boundary z‖ ≤ ‖p - boundary w‖ := by
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := k_boundary.exists_min_norm
    (range_nonempty _) ((NearlyInternalOn.const p).sub .id)
  exact ⟨z, fun w => h _ ⟨_, rfl⟩⟩

omit [Params] [Props] in
lemma Clear.mem {p Y} (h : Clear p Y) : p ∈ domain := by
  rintro ⟨z, rfl⟩
  simpa using h.pos.trans_le (h.away z)

lemma clear_iff {p} : (∃ Y, Clear p Y) ↔ p ∈ domain := by
  obtain ⟨z, h⟩ := nearest p
  exact ⟨fun ⟨_, c⟩ => c.mem, fun hp => ⟨_, domain_pos hp z, h⟩⟩

section

variable {w : Coord} (hw : w ∈ cell periods)
include hw

lemma cell_abs : |w.1| ≤ per / 2 ∧ |w.2| ≤ cpi := by
  have h {x y : 𝓡} (hy : 0 < y) (hx : x ∈ uIcc (-(y / 2)) (y / 2)) : |x| ≤ y / 2 :=
    abs_le.mpr (by rwa [uIcc_of_le (by linarith)] at hx)
  exact ⟨h per_pos hw.1, by simpa using h two_mul_cpi_pos hw.2⟩

lemma cell_small : ‖w.1‖ ≤ span ∧ ‖w.2‖ ≤ 1 :=
  ⟨by simpa [norm_per] using AsymptoticField.norm_le_of_abs_le (cell_abs hw).1,
   by simpa using AsymptoticField.norm_le_of_abs_le (cell_abs hw).2⟩

lemma radius_shift (x : 𝓡) : ‖r (x + w.1)‖ ≤ max ‖r x‖ ‖w.1‖ := by
  have : ‖r (x + w.1) - r x‖ ≤ ‖w.1‖ := by
    rw [← chord x (cell_abs hw).1]
    exact le_max_left ..
  trop

lemma chord_clear (z : Coord) :
    max ‖w.1‖ (‖r z.1‖ * ‖w.2‖) ≤ ‖boundary z - boundary (z + w)‖ := by
  rw [norm_sub_rev, boundary_eq, boundary_eq, Prod.fst_add, Prod.snd_add]
  have hr (x) : 0 ≤ (pos x).1 := (r_pos x).le
  have ha : |z.2 + w.2 - z.2| ≤ cpi := by simpa using (cell_abs hw).2
  rw [MovingLoop.rev_chord_abs (hr _) (hr _) ha, chord _ (cell_abs hw).1, add_sub_cancel_left]
  exact le_rfl

end

lemma to_surface (y : AsymptoticVector3) : ‖chart y - boundary (label y)‖ ≤ ‖y 2‖ := by
  rw [boundary_eq]
  change ‖MovingLoop.rev (y 1) (meridian (y 0) _) - MovingLoop.rev (y 1) (pos (y 0))‖ ≤ _
  rw [MovingLoop.norm_rev_sub]
  exact Track.meridian_height ..

lemma clear_far (p : AsymptoticVector3) (hp : span < ‖p‖) : Clear p ‖p‖ := by
  refine ⟨by trop [hp], fun z => ?_⟩
  unfold boundary
  trop [hp, Track.size (coord z 0) (by simp)]

lemma height_clear {y : AsymptoticVector3} (hy : ‖y 2‖ < reach) (z) :
    ‖y 2‖ ≤ ‖chart y - boundary z‖ := by
  by_contra! h
  have h1 := hy.trans reach_lt_one
  obtain ⟨w, e, h'⟩ := Track.cover h1 _ (h.trans h1)
  have hd : ‖w 2 - y 2‖ < ‖y 2‖ :=
    (norm_le_pi_norm (w - y) 2).trans_lt (h'.trans_lt h)
  have hw : ‖w 2‖ < 1 := by trop
  have : w 2 = 0 := ((Track.eq_iff (a := coord z 0) (by simp) hw).mp e).2
  simp [this] at hd

lemma chart_domain {y : AsymptoticVector3} (hy : ‖y 2‖ < reach) (h : y 2 ≠ 0) :
    chart y ∈ domain :=
  Clear.mem ⟨norm_pos_iff.mpr h, height_clear hy⟩

lemma near_clear {p : AsymptoticVector3} {z : Coord} (hz : ∀ w, ‖p - boundary z‖ ≤ ‖p - boundary w‖)
    {w} (hw : w ∈ cell periods) :
    max ‖w.1‖ (‖r z.1‖ * ‖w.2‖) ≤ ‖p - boundary (z + w)‖ := by
  refine (chord_clear hw z).trans (um_via p ?_ le_rfl)
  rw [norm_sub_rev]
  apply hz

lemma chart_nearest {y : AsymptoticVector3} (hy : ‖y 2‖ < reach) (w) :
    ‖chart y - boundary (label y)‖ ≤ ‖chart y - boundary w‖ :=
  (to_surface y).trans (height_clear hy w)

end

/-! ## Meridian geometry jets and orientation -/

section

variable [Scale]

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
variable [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {e : E} {D : Set E}

/-- Transport affine maps by constant directional derivatives. -/
lemma aff {f : E → Y} {Q : Set Y} (h0 : 0 ∈ D)
    (h : ∀ v ∈ D, ∃ w, (∀ y, HasRegularDerivAlongAt y v f w) ∧ w ∈ Q) :
    PositiveOrderJetBound D f e Q := by
  obtain ⟨_, hz, _⟩ := h 0 h0
  refine .of_dirDerivWithin_const (hz e).reg (.inl h0) fun v hv => ?_
  obtain ⟨w, hw, hq⟩ := h v hv
  exact ⟨w, hq, funext fun y => (hw y).eqn⟩

omit [Scale] [NormedSpace 𝓡 E] in
lemma rad_mono {X Y : ℝ} (h : X ≤ Y) : (rad X : Set E) ⊆ rad Y := fun _ hv => le_trans hv h

omit [Scale] [NormedSpace 𝓡 E] in
lemma rad_zero {X : ℝ} (h : 0 ≤ X) : (0 : E) ∈ rad X := norm_zero.trans_le h

variable [EmissionCurve]

abbrev tx := dirDerivWithin univ Chart.ex chart
abbrev ta := dirDerivWithin univ Chart.ea chart
abbrev th := dirDerivWithin univ Chart.eh chart

variable [Params]

/-- Jet widths respect local coordinates at period scales, with
controlled heights. -/
structure Pose (D : Set E) (y : E → AsymptoticVector3) (e : E) : Prop where
  x : PositiveOrderJetBound D (fun u => y u 0) e (rad span)
  a : PositiveOrderJetBound D (fun u => y u 1) e (rad 1)
  h : JetBound D (fun u => y u 2) e 1

variable [Props]

omit [EmissionCurve] [Props] in
lemma slope_rate {f : 𝓡 → 𝓡} {x : 𝓡} (hf : JetBound cap f x span) :
    JetBound cap (dirDerivWithin univ 1 f) x 1 := by
  refine (hf.dirDerivWithin_of_width 1 span_pos' ?_).mono (by trop [span_pos'])
  intro c hc
  simp [cap, hc]

namespace Pose
variable {y : E → AsymptoticVector3} (p : Pose D y e)
include p

lemma R : JetBound D (fun u => Chart.R (y u)) e ‖r (y e 0)‖ :=
  (((jet_r _).comp p.x).add (p.h.mul ((jet_nr _).comp p.x))).mono (by trop [one_le_r (y e 0)])

private lemma slope {f n} (hf : JetBound cap f (y e 0) span) (hn : JetBound cap n (y e 0) 1) :
    JetBound D (fun u => Chart.slope f n (y u)) e 1 :=
  (((slope_rate hf).comp (f := fun u => y u 0) p.x).add
    (p.h.mul ((slope_rate (hn.mono one_le_span)).comp (f := fun u => y u 0) p.x))).mono
    (by simp)

lemma X : JetBound D (fun u => tx (y u)) e 1 := by
  have hr := p.slope ((jet_r _).mono (r_le _)) (jet_nr _)
  simp only [tx, Chart.dx]
  exact JetBound.vec3 ((hr.mul ((cjet_ccos _).comp p.a)).mono (by simp))
    ((hr.mul ((cjet_csin _).comp p.a)).mono (by simp)) (p.slope (jet_z _) (jet_nz _))

lemma H : JetBound D (fun u => th (y u)) e 1 := by
  have hr := (jet_nr _).comp p.x
  simp only [th, Chart.dh]
  exact JetBound.vec3 ((hr.mul ((cjet_ccos _).comp p.a)).mono (by simp))
    ((hr.mul ((cjet_csin _).comp p.a)).mono (by simp)) ((jet_nz _).comp p.x)

lemma A : JetBound D (fun u => ta (y u)) e ‖r (y e 0)‖ := by
  simp only [ta, Chart.da]
  exact JetBound.vec3 ((p.R.mul ((cjet_csin _).comp p.a)).neg.mono (by simp))
    ((p.R.mul ((cjet_ccos _).comp p.a)).mono (by simp)) ((JetBound.const 0).mono (by simp))

end Pose

omit [EmissionCurve] [Props] in
lemma pose {x a : E → 𝓡} (hx : PositiveOrderJetBound D x e (rad span))
    (ha : PositiveOrderJetBound D a e (rad 1)) : Pose D (fun u => coord (x u, a u) 0) e :=
  ⟨hx, ha, (JetBound.const 0).mono (by simp)⟩

lemma boundary_x (z : Coord) : dirDerivWithin univ Xdir boundary z = tx (coord z 0) := by
  rw [← Trace.coord_tangent (X := boundary) (χ := chart) (fun _ => rfl) (Track.reg.regAt univ_mem),
    show coord Xdir 0 = Chart.ex by ext i; fin_cases i <;> rfl]

lemma boundary_a (z : Coord) : dirDerivWithin univ Adir boundary z = ta (coord z 0) := by
  rw [← Trace.coord_tangent (X := boundary) (χ := chart) (fun _ => rfl) (Track.reg.regAt univ_mem),
    show coord Adir 0 = Chart.ea by ext i; fin_cases i <;> rfl]

lemma normal_eq (z : Coord) :
    normal boundary z = ta (coord z 0) ⨯₃ tx (coord z 0) := by
  rw [normal, boundary_a, boundary_x]

lemma chart_eq (y : AsymptoticVector3) :
    chart y = boundary (label y) + y 2 • th y := by
  rw [th, Chart.dh]
  ext i
  fin_cases i <;> simp [boundary, Chart.eq, label, coord, Chart.R, Chart.Z, Chart.line, add_mul,
    mul_assoc]

omit [EmissionCurve] [Params] [Props] in
private lemma cyl_meridian (a r z : 𝓡) :
    Trip.cyl a ![r * ccos a, r * csin a, z] = .mk r z 0 := by
  simpa [Trip.cart, Trip.r, Trip.a, Trip.z, Trip.mk, mul_comm r]
    using Trip.cyl_cart a (.mk r z 0)

lemma orientation (y : AsymptoticVector3) :
    th y ⬝ᵥ ta y ⨯₃ tx y = Chart.R y * Chart.g y := by
  rw [ta, tx, Chart.crossH, th, Chart.dh, cyl_meridian, Chart.g]
  rw [mul_comm (nr _), mul_comm (nz _)]

lemma orientation_pos (z : Coord) :
    0 < dirDerivWithin univ (coord 0 1) chart (coord z 0) ⬝ᵥ normal boundary z := by
  rw [show coord 0 1 = Chart.eh by ext i; fin_cases i <;> rfl, normal_eq, ← th, orientation]
  have hy : ‖coord z 0 2‖ < 1 := by simp [coord]
  exact mul_pos (Chart.R_bound hy).1 (Chart.g_bound hy).1

lemma embedded (z : Coord) : EmbeddedAt periods boundary z where
  flat := by
    have h := orientation_pos z
    unfold normal at h
    refine ⟨fun e => by simp [e] at h, fun e => by simp [e] at h, ?_⟩
    rw [boundary_x, boundary_a, tx, ta, Chart.dotA, Chart.dx, cyl_meridian]
    exact mul_zero _
  inj w hw he := by
    have h := chord_clear hw z
    rw [he, sub_self] at h
    rw [← norm_le_zero_iff, Prod.norm_def]
    trop [h, one_le_r z.1]

lemma Pose.cross_lb {y : E → AsymptoticVector3} (p : Pose D y e) (hy : ‖y e 2‖ < 1) :
    ‖r (y e 0)‖ ≤ ‖ta (y e) ⨯₃ tx (y e)‖ := by
  have h := norm_dotProduct_le (th (y e)) (ta (y e) ⨯₃ tx (y e))
  rw [orientation, norm_mul, (Chart.g_bound hy).2, mul_one, (Chart.R_bound hy).2] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) p.H.norm)

/-! ## Simultaneous displacement in the kernel

Move source and target together. To bound jets of their displacement, write
the difference as a sum of integrals of chart tangents, moving in one variable
at a time. -/

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

private lemma along {z : E → Coord} {d : E → 𝓡} {A B : ℝ} (v : Coord)
    (hz : RegularAt z e) (hd : JetBound D d e A)
    (h : ∀ t ∈ uIcc (0 : 𝓡) 1,
      JetBound D (fun u => dirDerivWithin univ v boundary (z u + t • (d u • v))) e B) :
    JetBound D (fun u => boundary (z u + d u • v) - boundary (z u)) e (A * B) := by
  obtain ⟨S, hs, he, hr⟩ := hz.prod hd.reg
  let f (u : E) (t : 𝓡) := d u • dirDerivWithin univ v boundary (z u + t • (d u • v))
  have hf : RegularOn (fun p => f p.1 p.2) (S ×ˢ uIcc 0 1) := by
    have r := hr.comp (f := Prod.fst) RegularOn.id.fst
      (show MapsTo Prod.fst (S ×ˢ uIcc (0 : 𝓡) 1) S from fun _ hp => hp.1)
    exact r.snd.smul ((regular_boundary.cd uniqueDiffOn_univ v).after
      (r.fst.add (RegularOn.id.snd.smul (r.snd.smul (.const v)))))
  have hj := JetBound.ci (f := f) hf hs he (fun t ht => hd.smul (h t ht))
  refine (hj.mono (by simp)).congr (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← intervalIntegral_dirDerivWithin_segment
    regular_boundary.ni regular_boundary.diff (mapsTo_univ ..)]
  simp_rw [dirDerivWithin_smul_dir]
  rfl

variable {x a : E → 𝓡} (hx : PositiveOrderJetBound D x e (rad span))
  (ha : PositiveOrderJetBound D a e (rad 1))
include hx ha

private lemma turn (b : 𝓡) :
    JetBound D (fun u => boundary (x u, a u + b) - boundary (x u, a u)) e (‖b‖ * ‖r (x e)‖) := by
  have h := along (D := D) (B := ‖r (x e)‖) Adir (hx.reg.prod ha.reg) (JetBound.const b) (by
    intro t _
    simp only [boundary_a]
    simpa [Adir, coord] using (pose hx (ha.add_const (t * b))).A)
  simpa [Adir] using h

private lemma move {d : E → 𝓡} {A} (hd : JetBound D d e A) (hs : A ≤ span) :
    JetBound D (fun u => boundary (x u + d u, a u) - boundary (x u, a u)) e A := by
  have h := along (B := 1) Xdir (hx.reg.prod ha.reg) hd (by
    intro t ht
    simp only [boundary_x]
    have ht1 := dc_norm_step ht
    have hj := ((hx.toOffset (hd.nonneg.trans hs)).add
      (((JetBound.const t).mul hd).toOffset)).mono (show _ ≤ span by trop [hd.nonneg, hs, ht1])
    simpa [Xdir] using (pose hj.toMap ha).X)
  simpa [Xdir] using h

omit hx ha

/-- At widths respecting the collar (`Pose`), and with an angular offset,
the displacement costs only the local scale (axial displacement + height
+ angular offset times local radius; sum interpreted as max). -/
lemma Pose.drift {y : E → AsymptoticVector3} (p : Pose D y e)
    (x : E → 𝓡) (b : 𝓡) {A R : ℝ}
    (hh : JetBound D (fun u => y u 2) e R)
    (hd : JetBound D (fun u => x u - y u 0) e A) (hs : A ≤ span)
    (ha : A ≤ R) (hb : ‖r (y e 0)‖ * ‖b‖ ≤ R) :
    JetBound D (fun u => chart (y u) - boundary (x u, y u 1 + b)) e R := by
  have hj := turn p.x p.a b
  have hk := move p.x (p.a.add_const b) hd hs
  refine (((hh.smul p.H).sub (hk.add hj)).mono (by trop [ha, hb])).congr ?_
  filter_upwards with u
  rw [chart_eq, add_sub_cancel .., sub_add_sub_cancel]
  unfold label
  abel

end

/-! ## Cauchy estimate via curl and divergence -/

section

variable [Scale]

/-- Test directions in collar coordinates: time directions `U`, spatial widths `X,A,H`. -/
def rudder (U : Set 𝓡) (X A H : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  {q | q.1 ∈ U ∧ ‖q.2 0‖ ≤ X ∧ ‖q.2 1‖ ≤ A ∧ ‖q.2 2‖ ≤ H}

private lemma decompose (x a b : AsymptoticVector3) (hn : a ⨯₃ b ⬝ᵥ (a ⨯₃ b) ≠ 0) :
    let n := a ⨯₃ b
    x = (n ⬝ᵥ n)⁻¹ • ((x ⬝ᵥ n) • n + (x ⬝ᵥ a) • (b ⨯₃ n) + (x ⬝ᵥ b) • (n ⨯₃ a)) := by
  intro n
  rw [← CrossMatrix.dual_frame x n a b, inv_smul_smul₀ hn]

/-- Satisfies the harmonic equations in space. -/
def Still [EmissionCurve] (φ : 𝓡 × AsymptoticVector3 → 𝓡)
    (v : 𝓡 × AsymptoticVector3 → AsymptoticVector3) (q : 𝓡 × AsymptoticVector3) : Prop :=
  HarmonicAt chart (fun y => φ (q.1, y)) (fun y => v (q.1, y)) q.2

variable {q : 𝓡 × AsymptoticVector3} {n : ℕ}
private abbrev sx : 𝓡 × AsymptoticVector3 := (0, Chart.ex)
private abbrev sa : 𝓡 × AsymptoticVector3 := (0, Chart.ea)
private abbrev sh : 𝓡 × AsymptoticVector3 := (0, Chart.eh)

variable {U : Set 𝓡} {X A M : ℝ}
local notation "T" => rudder U X A 0
local notation "D" => rudder U X A base

private lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.MixedJet.dot
    {f g : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {B : ℝ}
    (hf : MixedJet T D n f q M) (hg : MixedJet T D n g q B) :
    MixedJet T D n (fun x => f x ⬝ᵥ g x) q (M * B) :=
  hf.leibniz hg _ (fun h k => h.dot k) (fun h k => h.dirDerivWithin_dot k)

private lemma down : T ⊆ D := fun _ h =>
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans base_pos.le⟩

section
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f : 𝓡 × AsymptoticVector3 → Y} {B : ℝ}

private lemma lower (hf : JetBound D f q M) : MixedJet T D n f q M :=
  .of_cjet hf down subset_rfl

variable [ModelVectorSpace Y Y₀]

private lemma rise (hf : MixedJet T D n f q M)
    (hh : MixedJet T D n (dirDerivWithin univ sh f) q B) (hb : base * B ≤ M) :
    MixedJet T D (n + 1) f q M := by
  refine .succ hf.cjet fun v hv => ?_
  let u : 𝓡 × AsymptoticVector3 := level 0 v
  have hu : u ∈ T := ⟨hv.1, hv.2.1, hv.2.2.1, (show ‖(0 : 𝓡)‖ ≤ 0 by simp)⟩
  have h := (hf.thin_dirDerivWithin hu).add ((MixedJet.const (v.2 2)).smul hh)
  refine (h.mono (by trop [hb, hh.nonneg, hv.2.2.2])).congr ?_
  filter_upwards with x
  rw [← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir]
  have : u + v.2 2 • sh = v := by
    ext i
    · simp [u, level, sh]
    · simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply]
      fin_cases i <;> simp [u, level, coord, label, Chart.eh]
  rw [this]
end

variable [Params] (hw : Range U X A)
include hw

namespace Range

lemma xpos : 0 < X := base_pos.trans_le hw.xsmall
lemma apos : 0 < A := base_pos.trans_le hw.asmall

variable {H : ℝ}

lemma zero_rudder (h : 0 ≤ H) : 0 ∈ rudder U X A H := by
  simp [rudder, hw.zero, hw.xpos.le, hw.apos.le, h]

lemma pose (hh : ‖q.2 2‖ ≤ 1) (h : 0 ≤ H) (h' : H ≤ 1) :
    Pose (rudder U X A H) Prod.snd q where
  x := aff (hw.zero_rudder h) fun _ hv =>
    ⟨_, fun _ => HasRegularDerivAlongAt.id.snd.apply 0, hv.2.1.trans hw.xlarge⟩
  a := aff (hw.zero_rudder h) fun _ hv =>
    ⟨_, fun _ => HasRegularDerivAlongAt.id.snd.apply 1, hv.2.2.1.trans hw.alarge⟩
  h := PositiveOrderJetBound.cjet (aff (hw.zero_rudder h) fun _ hv =>
    ⟨_, fun _ => HasRegularDerivAlongAt.id.snd.apply 2, hv.2.2.2.trans h'⟩) hh

lemma base_scale [EmissionCurve] [Props] (x : 𝓡) : base ≤ scale X A x := by
  unfold scale
  trop [hw.xsmall, hw.asmall, one_le_r x]

end Range

private lemma sx_mem (c : 𝓡) (hc : ‖c‖ = base) : c • sx ∈ T := by
  simp [rudder, sx, Chart.ex, hw.zero, hc, hw.xsmall, hw.apos.le]

private lemma sa_mem (c : 𝓡) (hc : ‖c‖ = base) : c • sa ∈ T := by
  simp [rudder, sa, Chart.ea, hw.zero, hc, hw.asmall, hw.xpos.le]

variable [EmissionCurve] [Props] (hh : ‖q.2 2‖ < 1)
variable {φ : 𝓡 × AsymptoticVector3 → 𝓡} {v : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {B : ℝ}
variable (hs : ∀ᶠ y in 𝓝 q, Still φ v y)
include hs hh

private lemma rise_φ (hφ : MixedJet T D n φ q M)
    (hv : MixedJet T D n v q B) (hb : base * B ≤ M) :
    MixedJet T D (n + 1) φ q M := by
  have p := hw.pose hh.le base_pos.le base_lt.le
  refine rise hφ ((Asymptotic.MixedJet.dot hv (lower p.H)).congr ?_) (by simpa)
  filter_upwards [hs, hφ.reg.eventually] with y s hy
  exact (hy.dirDerivWithin_right _).symm.trans (s.grad _)

private abbrev normalC (y : 𝓡 × AsymptoticVector3) := ta y.2 ⨯₃ tx y.2
private abbrev load (v : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
    (F : AsymptoticVector3 → AsymptoticVector3) (y : 𝓡 × AsymptoticVector3) :=
  dirDerivWithin univ sh v y ⬝ᵥ F y.2

local notation "L" => ‖r (Prod.snd q 0)‖

private lemma loads (hv : MixedJet T D n v q B) :
    MixedJet T D n (load v ta) q (B / base) ∧
    MixedJet T D n (load v tx) q (B / base) ∧
    MixedJet T D n (fun y => dirDerivWithin univ sh v y ⬝ᵥ normalC y) q ((B / base) * L) := by
  have tan (d : 𝓡 × AsymptoticVector3) (h : ∀ c : 𝓡, ‖c‖ = base → c • d ∈ T) :
      MixedJet T D n (dirDerivWithin univ d v) q (B / base) := by
    rw [div_eq_mul_inv, mul_comm]
    obtain ⟨c, hc⟩ := exists_norm_col_eq base_pos
    exact hv.charge (inv_pos.mpr base_pos) le_rfl ⟨c, by rwa [inv_inv], .inl (h c hc)⟩
  have hx := tan sx (sx_mem hw)
  have ha := tan sa (sa_mem hw)
  have p := hw.pose hh.le base_pos.le base_lt.le
  refine ⟨?_, ?_, ?_⟩
  · refine ((Asymptotic.MixedJet.dot ha (lower p.H)).mono (by simp)).congr ?_
    filter_upwards [hs, hv.reg.eventually] with y s hy
    rw [load, sh, sa, ← hy.dirDerivWithin_right, ← hy.dirDerivWithin_right]
    exact s.symm ..
  · refine ((Asymptotic.MixedJet.dot hx (lower p.H)).mono (by simp)).congr ?_
    filter_upwards [hs, hv.reg.eventually] with y s hy
    rw [load, sh, sx, ← hy.dirDerivWithin_right, ← hy.dirDerivWithin_right]
    exact s.symm ..
  · have h := ((Asymptotic.MixedJet.dot ha (lower (p.X.cross p.H))).add
      (Asymptotic.MixedJet.dot hx (lower (p.H.cross p.A)))).neg
    refine (h.mono (by trop [hv.nonneg, one_le_r (q.2 0)])).congr ?_
    filter_upwards [hs, hv.reg.eventually] with y s hy
    rw [sh, sx, sa, ← hy.dirDerivWithin_right, ← hy.dirDerivWithin_right, ← hy.dirDerivWithin_right,
      eq_neg_iff_add_eq_zero, ← add_assoc]
    exact s.cyclic ..

private lemma rise_v (hv : MixedJet T D n v q B) :
    MixedJet T D (n + 1) v q B := by
  have p := hw.pose hh.le base_pos.le base_lt.le
  obtain ⟨ha, hx, hn⟩ := loads hw hh hs hv
  have hL : 1 ≤ L := one_le_r _
  have hj : JetBound D normalC q L := (p.A.cross p.X).mono (by simp)
  have hl : L * L ≤ ‖normalC q ⬝ᵥ normalC q‖ := by
    rw [norm_dotProduct_self, normalC]
    trop [p.cross_lb hh]
  have he : normalC q ⬝ᵥ normalC q ≠ 0 := norm_pos_iff.mp (by trop [hL, hl])
  have hi := (hj.dot hj).inv he hl
  have h := (lower hi).smul
    (((hn.smul (lower hj)).add
      (ha.smul (lower (p.X.cross hj)))).add
      (hx.smul (lower (hj.cross p.A))))
  refine rise hv (h.congr ?_) (by trop [hv.nonneg, hL])
  filter_upwards [(hj.dot hj).reg.diff.continuousAt.eventually_ne he] with y hy
  exact decompose _ _ _ hy

/-- Tangential estimates suffice: use spatial curl and divergence for the missing
velocity derivative, then the gradient identity. -/
lemma maxwell (hφ : JetBound T φ q M) (hv : JetBound T v q B) (hb : base * B ≤ M) :
    JetBound D φ q M ∧ JetBound D v q B := by
  have j (n : ℕ) : MixedJet T D n φ q M ∧ MixedJet T D n v q B := by
    induction n with
    | zero => exact ⟨MixedJet.zero_iff.mpr hφ, MixedJet.zero_iff.mpr hv⟩
    | succ n ih =>
      exact ⟨rise_φ hw hh hs ih.1 ih.2 hb, rise_v hw hh hs ih.2⟩
  exact ⟨MixedJet.all (fun n => (j n).1), MixedJet.all (fun n => (j n).2)⟩

end

end HarmonicTransfer.EmissionCurve.Shoal

end

end OAI.MathematicalPhysics.NavierStokes
