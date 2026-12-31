module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Installing metric and gas from panel readings

* `Lamp` is joint metric and (masked root) brightness at a point.
  `Lamp.make` installs from a frame; `Lamp.Seen` is correct realization (once
  Cartesian temporality/orientation is known); includes frame covariance,
  compatibility, smoothness tools.
* `Lamp.play`: given realization of radial `Pulse` (ν=1) in a panel, the
  corresponding physical spacetime metric and Render root satisfy the
  equations required in staging (`Lamp.Laws`).
* `garden`: panel exhibiting Minkowski space as a radial core.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Real (exp)

section frame
variable {G A : Mat 4 4} {q r σ : ℝ}

theorem FrameEq.unpack (h : FrameEq G A q r) :
    G = pull (r • baseMat q) A⁻¹ := by
  rw [← h.eqn, ← pull_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det), pull_one]

theorem FrameEq.unique {G' : Mat 4 4} (h : FrameEq G A q r) (h' : FrameEq G' A q r) : G = G' :=
  h.unpack.trans h'.unpack.symm

theorem FrameEq.ortho (h : FrameEq G A q r) {M : Mat 2 2} (hm : Mᵀ * M = 1) :
    FrameEq G (A * angBlock M) q r := by
  refine ⟨h.pos, ?_⟩
  rw [pull_mul, h.eqn, smul_pull, baseMat, pull_blocks_angBlock, pull, mul_one, hm]

theorem View.ortho (h : View G A q r σ) {M : Mat 2 2} (hm : Mᵀ * M = 1) :
    View G (A * angBlock M) q r σ := by
  refine ⟨h.toFrameEq.ortho hm, h.sliced, h.sign, ?_⟩
  have e : (A * angBlock M).col 1 = A.col 1 := by
    rw [← mulVec_single_one, ← mulVec_single_one, single_pack4_one, ← mulVec_mulVec,
      angBlock_mulVec, mulVec_zero]
  change 0 < σ * (A * angBlock M).col 1 0
  rw [e]
  exact h.orient

theorem FrameEq.rel {P : Panel} {t} {g g' : SO} (h : FrameEq G (P.frame t g) q r)
    (hp : P.RegularAt 1 t g) (e : g.ang = g'.ang) : FrameEq G (P.frame t g') q r := by
  rw [← Panel.frame_rel e (hp.smooth.differentiableAt one_ne_zero)]
  exact h.ortho (SO.ortho_rel e)

theorem FrameEq.scale (h : FrameEq G A q r) {a : ℝ} (ha : 0 < a) :
    FrameEq G (a • A) q (a^2 * r) :=
  ⟨mul_pos (pow_pos ha _) h.pos, by rw [pull_smul, h.eqn, smul_smul]⟩

theorem View.scale (h : View G A q r σ) {a : ℝ} (ha : 0 < a) :
    View G (a • A) q (a^2 * r) σ := by
  refine ⟨h.toFrameEq.scale ha, h.sliced, h.sign, ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_pos ha h.orient

/-- Metric spin identity from frame equations (applied with `M = SO.spin g`). -/
theorem FrameEq.through (h : FrameEq G A q r) {G' M : Mat 4 4} {a : ℝ}
    (ha : 0 < a) (h' : FrameEq G' (M * A) q (a * r)) :
    pull G' M = a • G :=
  (FrameEq.unique ⟨h'.pos, by rw [← pull_mul, h'.eqn]⟩ (h.smul ha))

end frame

open Render.Gas

structure Lamp where
  metric : EAlg.Ten ℝ
  root : V 3 → ℝ

namespace Lamp
open scoped RealArith

section
variable (L : Lamp)

def mat : Mat 4 4 := EAlg.mat L.metric
def beam (x : V 4) : V 3 → ℝ := promote 1 (fun _ => L.root) x

theorem beam_zero (x : V 4) : L.beam x 0 = 0 := by
  simp [beam, promote]

structure Seen (x : V 4) (A : Mat 4 4) (q r σ : ℝ) (f : ℝ → ℝ) : Prop
    extends View L.mat A q r σ where
  ne : x ≠ 0
  profile : Profile 1 L.root
  arc : ArcRoot A q σ (L.beam x) f
end

theorem ext {L L' : Lamp} (hm : L.mat = L'.mat) (hr : L.root = L'.root) :
    L = L' :=
  congrArg₂ mk (EAlg.mat_injective hm) hr

section
variable {L L' : Lamp} {x : V 4} {A : Mat 4 4} {q r σ : ℝ} {f f' : ℝ → ℝ}

theorem root_eq (hx : x ≠ 0) (hp : Profile 1 L.root) (p : V 3) :
    L.root p = chi (rad p) * (rad x * L.beam x (dir p)) := by
  have e := demote_promote (U := fun _ => L.root) hx one_ne_zero hp
  simpa only [beam, demote, pow_one] using congrFun e.symm p

theorem beam_scale {a : ℝ} (ha : 0 < a) (p : V 3) :
    L.beam (a • x) p = a⁻¹ * L.beam x p := by
  simp only [beam, promote, rad_smul, abs_of_pos ha, pow_one, mul_assoc,
    div_eq_mul_inv, mul_inv, mul_left_comm]

namespace Seen
variable (h : L.Seen x A q r σ f)
include h

theorem unique (h' : L'.Seen x A q r σ f) : L = L' := by
  refine Lamp.ext (h.toFrameEq.unique h'.toFrameEq) ?_
  have e := h.arc.ext_fun h.toView h'.arc (by rw [beam_zero, beam_zero])
  funext p
  rw [root_eq h.ne h.profile, root_eq h.ne h'.profile, e]

theorem nonneg (hf : ∀ z, 0 < z → 0 ≤ f z) (p : V 3) : 0 ≤ L.root p := by
  rw [root_eq h.ne h.profile]
  refine mul_nonneg (chi_nonneg _) (mul_nonneg (rad_nonneg _) ?_)
  by_cases hp : dir p = 0
  · rw [hp, beam_zero]
  · exact h.arc.nonneg h.toView hf hp

theorem dark (hf : ∀ z, 0 < z → f z = 0) : L.root = 0 := by
  have e := (h.arc.congr hf).ext_fun h.toView (ArcRoot.zero ..) (beam_zero ..)
  funext p
  rw [root_eq h.ne h.profile, e, Pi.zero_apply, Pi.zero_apply, mul_zero, mul_zero]

theorem congr (he : ∀ z, 0 < z → f z = f' z) :
    L.Seen x A q r σ f' :=
  ⟨h.toView, h.ne, h.profile, h.arc.congr he⟩

theorem ortho {M : Mat 2 2} (hm : Mᵀ * M = 1) :
    L.Seen x (A * angBlock M) q r σ f :=
  ⟨h.toView.ortho hm, h.ne, h.profile, h.arc.ortho hm⟩

omit h in
theorem rel {P : Panel} {t} {g g' : SO} (h : L.Seen x (P.frame t g) q r σ f)
    (hp : P.RegularAt 1 t g) (e : g.ang = g'.ang) :
    L.Seen x (P.frame t g') q r σ f := by
  rw [← Panel.frame_rel e (hp.smooth.differentiableAt one_ne_zero)]
  exact h.ortho (SO.ortho_rel e)

theorem swap (hq : 0 < q) (he : ∀ z, 0 < z → f' (2*q/z) = f z) :
    L.Seen x (A * swapFrame q) q r (-σ) f' :=
  ⟨h.toView.swap hq, h.ne, h.profile, h.arc.swap hq he⟩

theorem scale {a : ℝ} (ha : 0 < a) :
    L.Seen (a • x) (a • A) q (a^2 * r) σ (fun z => a * f z) := by
  refine ⟨h.toView.scale ha, smul_ne_zero ha.ne' h.ne, h.profile, ?_⟩
  rw [show L.beam (a • x) = _ from funext (beam_scale ha)]
  exact h.arc.scale ha

/-- Compatibility of root with spin. For metric see `FrameEq.through`. -/
theorem spin {g : SO} {r' : ℝ}
    (h' : L'.Seen (g.spin *ᵥ x) (g.spin * A) q r' σ f)
    (p : V 3) : L'.root (g.1 *ᵥ p) = L.root p := by
  have e := h'.arc.ext_fun h'.toView (h.arc.spin g) (by rw [beam_zero, mulVec_zero, beam_zero])
  rw [root_eq h'.ne h'.profile, root_eq h.ne h.profile, e, SO.rad_spin,
    dir, SO.rad_mulVec]
  beta_reduce
  rw [mulVec_smul, mulVec_mulVec, SO.transpose_mul, one_mulVec, dir]

end Seen
end

/-- Install joint data from one panel reading (or more generally a basis `A`).
`f` is the pulse in ν=0 normalization; only `z > 0` relevant. -/
def make (x : V 4) (A : Mat 4 4) (q r σ : ℝ) (f : ℝ → ℝ) : Lamp :=
  let g := EAlg.ten (pull (r • baseMat q) A⁻¹)
  ⟨g, demote 1 (fun _ => arcImage (EAlg.mat g) A σ f) x⟩

section
variable {x : V 4} {A : Mat 4 4} {q r σ : ℝ} {f : ℝ → ℝ}

theorem frame_make (hd : A.det ≠ 0) (hr : 0 < r) :
    FrameEq (make x A q r σ f).mat A q r := by
  have h : FrameEq (pull (r • baseMat q) A⁻¹) A q r :=
    ⟨hr, by rw [← pull_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), pull_one]⟩
  unfold make mat
  simpa only [EAlg.mat_ten_of_isSymm h.lorentz.isSymm]

theorem seen_make (hx : x ≠ 0) (h : View (make x A q r σ f).mat A q r σ) :
    (make x A q r σ f).Seen x A q r σ f := by
  let B := fun _ : V 4 => arcImage (make x A q r σ f).mat A σ f
  have ha : ArcRoot A q σ (B x) f := h.image _
  refine ⟨h, hx, demote_profile 1 B x, ha.of_agree h fun p hp => ?_⟩
  exact promote_demote (k := 1) (B := B) hx (ha.homo h) hp

end

/-! ### Smoothness -/

section

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {a : D}

/-- Smoothness of a joint sample at prescribed momentum. -/
structure Soft (k : ℕ∞ω) (L : D → Lamp) (p : D → V 3) (a : D) : Prop where
  metric : ContDiffAt ℝ k (fun b => (L b).metric) a
  root : ContDiffAt ℝ k (fun b => (L b).root (p b)) a

/-- Input gas `f` on nonnegative arcs arises from smooth density `d(u)` (u = squared
arc radius), supported in (0,Z) locally uniformly. -/
def Density (k : ℕ∞ω) (f : D → ℝ → ℝ) (a : D) : Prop :=
  ∃ (d : D → ℝ → ℝ) (Z : ℝ),
    (∀ u : D → ℝ, ContDiffAt ℝ k u a → ContDiffAt ℝ k (fun b => d b (u b)) a) ∧
    ∀ᶠ b in 𝓝 a, (∀ u, d b u ≠ 0 → u ∈ Ioo 0 Z) ∧
      ∀ z, 0 < z → f b z = z^2 * d b (z^2)

variable {L : D → Lamp} {x : D → V 4} {q r : D → ℝ} {f : D → ℝ → ℝ}
  {A : D → Mat 4 4} {σ : ℝ} {p : D → V 3} {k : ℕ∞ω}

theorem Density.pulse {P : D → Pulse} {t : D → ℝ × ℝ} {Z : ℝ}
    (hd : ∀ u : D → ℝ, ContDiffAt ℝ k u a →
      ContDiffAt ℝ k (fun b => (P b).gas (t b, u b)) a)
    (hs : ∀ᶠ b in 𝓝 a, (P b).Support Z (t b)) :
    Density k (fun b => (P b).f (t b)) a := by
  refine ⟨fun b u => (P b).gas (t b, u), Z, hd, ?_⟩
  filter_upwards [hs] with b hb
  exact ⟨hb, fun _ hz => ite_eq_left hz⟩

theorem Density.congr {g : D → ℝ → ℝ} (h : Density k f a)
    (he : ∀ᶠ b in 𝓝 a, ∀ z, 0 < z → f b z = g b z) :
    Density k g a := by
  obtain ⟨d, Z, hd, h⟩ := h
  refine ⟨d, Z, hd, ?_⟩
  filter_upwards [he, h] with b e hb
  exact ⟨hb.1, fun z hz => (e z hz).symm.trans (hb.2 z hz)⟩

theorem Density.mul_left {c : D → ℝ} (h : Density k f a) (hc : ContDiffAt ℝ k c a) :
    Density k (fun b z => c b * f b z) a := by
  obtain ⟨d, Z, hd, h⟩ := h
  refine ⟨fun b u => c b * d b u, Z, fun u hu => hc.mul (hd u hu), ?_⟩
  filter_upwards [h] with b hb
  exact ⟨fun u hu => hb.1 u (right_ne_zero_of_mul hu),
    fun z hz => by rw [hb.2 z hz, mul_left_comm]⟩

protected theorem Density.zero : Density k (fun _ => 0) a :=
  ⟨fun _ _ => 0, 1, fun _ _ => contDiffAt_const,
    .of_forall (fun _ => ⟨fun _ h => (h rfl).elim, fun _ _ => (mul_zero _).symm⟩)⟩

theorem Density.bound (h : Density k f a) :
    ∃ M, ∀ᶠ b in 𝓝 a, ∀ z, M < z → f b z = 0 := by
  obtain ⟨d, Z, _, h⟩ := h
  refine ⟨√Z, ?_⟩
  filter_upwards [h] with b hb z hz
  have pos := (Real.sqrt_nonneg _).trans_lt hz
  have up : Z ≤ z^2 := (Real.sqrt_le_iff.mp hz.le).2
  have dz : d b (z^2) = 0 := by
    by_contra hn
    exact not_lt_of_ge up (hb.1 _ hn).2
  rw [hb.2 z pos, dz, mul_zero]

theorem Density.cd (h : Density k f a) (w : D → V 2) (hw : ContDiffAt ℝ k w a) :
    ContDiffAt ℝ k (fun b => f b (rad (w b)) / rad (w b)^2) a := by
  obtain ⟨d, Z, hd, h⟩ := h
  apply (hd _ (hw.dotProduct hw)).congr_of_eventuallyEq
  filter_upwards [h] with b hb
  rw [← rad_sq]
  rcases (rad_nonneg (w b)).eq_or_lt with hz | hz
  · rw [← hz, zero_pow (by decide), div_zero]
    exact (by_contra fun hn => lt_irrefl _ (hb.1 0 hn).1 : d b 0 = 0).symm
  · rw [hb.2 _ hz, mul_div_cancel_left₀ _ (pow_ne_zero _ hz.ne')]

theorem cd_metric_iff :
    ContDiffAt ℝ k (fun b => (L b).metric) a ↔ ContDiffAt ℝ k (fun b => (L b).mat) a := by
  refine ⟨fun h => EAlg.mat.contDiff.contDiffAt.comp _ h, fun h => ?_⟩
  apply (EAlg.ten.contDiff.contDiffAt.comp a h).congr_of_eventuallyEq
  exact .of_forall fun _ => (EAlg.ten_mat _).symm

theorem soft (hk : k ≤ ∞)
    (h : ∀ᶠ b in 𝓝 a, (L b).Seen (x b) (A b) (q b) (r b) σ (f b))
    (hx : ContDiffAt ℝ k x a)
    (hp : ContDiffAt ℝ k p a)
    (hA : ContDiffAt ℝ k A a)
    (hq : ContDiffAt ℝ k q a)
    (hr : ContDiffAt ℝ k r a)
    (hf : Density k f a) :
    Soft k L p a := by
  have v := h.self_of_nhds
  have hm : ContDiffAt ℝ k (fun b => (L b).mat) a := by
    have hi := hA.matrix_inv v.toFrameEq.det
    have hb := hr.smul (contDiff_baseMat.contDiffAt.comp a hq)
    apply ((hi.matrix_transpose.matrix_mul hb).matrix_mul hi).congr_of_eventuallyEq
    filter_upwards [h] with b hb using hb.toFrameEq.unpack
  refine ⟨cd_metric_iff.mpr hm, ?_⟩
  by_cases hz : p a = 0
  · have hz' := (continuous_rad.continuousAt.comp hp.continuousAt).eventually_lt
      (continuousAt_const (y := 3/4)) (by simp [hz])
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h, hz'] with b hb hr
    by_contra hn
    exact lt_asymm hr (hb.profile.support one_ne_zero hn).1
  have ray : SmoothRay k (fun b => (L b).mat) A q σ (fun b => dir (p b)) a := by
    have hd := (contDiffAt_dir hz).comp a hp
    refine ⟨hm, hA, hq.continuousAt, hd, fun e => ?_, ?_⟩
    · have he := rad_dir hz
      simp [e] at he
    · exact h.mono fun _ hb => ⟨_, hb.toView⟩
  have hd : ContDiffAt ℝ k (fun b => (L b).beam (x b) (dir (p b))) a := by
    obtain ⟨_, hu⟩ := hf.bound
    exact ray.arc (h.mono fun _ hb => hb.arc) hu hf.cd
  have hc := (contDiff_chi.of_le hk).contDiffAt.comp a ((contDiffAt_rad hz).comp a hp)
  apply (hc.mul (((contDiffAt_rad v.ne).comp a hx).mul hd)).congr_of_eventuallyEq
  filter_upwards [h] with b hb using root_eq hb.ne hb.profile _

end

/-! ### Passing to the equations -/

variable {G : Bichar.Met} {U : V 4 → V 3 → ℝ} {x : V 4}

/-- Physical equations needed in staging (as well as the transport equation for
the root). -/
structure Laws (G : Bichar.Met) (U : V 4 → V 3 → ℝ) (x : V 4) : Prop where
  operator : ∀ {p}, p ≠ 0 → operator 1 G U x p = 0
  transport : ∀ {p}, p ≠ 0 → transport G (U^2) x p = 0
  liouville : ∀ {p}, p ≠ 0 → liouville G (promote 1 U) x p = 0
  ricci : Coord.ricci G x = tensor (G x) (promote 1 U x ^ 2)
  einstein : Coord.einstein G x = tensor (G x) (promote 1 U x ^ 2)

theorem transport_sq {p : V 3} (hd : DifferentiableAt ℝ (Function.uncurry U) (x, p)) :
    transport G (U^2) x p = 2 * U x p * operator 1 G U x p := by
  rw [transport, show Function.uncurry (U^2) = (Function.uncurry U) ^ 2 from rfl,
    pow_two, fderiv_mul hd hd]
  simp only [operator, _root_.add_apply, _root_.smul_apply,
    Pi.pow_apply, Function.uncurry_apply_pair, smul_eq_mul, Nat.cast_one]
  rarith

theorem vacuum (hu : ∀ᶠ y in 𝓝 x, U y = 0) (hr : Coord.ricci G x = 0) :
    Laws G U x := by
  have hx := hu.self_of_nhds
  have au (p : V 3) : Function.uncurry U =ᶠ[𝓝 (x, p)] fun _ => 0 := by
    filter_upwards [continuousAt_fst.eventually hu] with y hy
    exact congrFun hy _
  have op (p : V 3) : operator 1 G U x p = 0 := by
    simp [operator, (au p).fderiv_eq, hx]
  have ten : tensor (G x) (promote 1 U x ^ 2) = 0 := by
    have e : promote 1 U x = 0 := by ext; simp [promote, hx]
    rw [e, zero_pow (by decide), tensor_zero]
  refine ⟨fun _ => op _, ?_, ?_, hr.trans ten.symm, ?_⟩
  · intro p _
    rw [transport_sq (differentiableAt_const _ |>.congr_of_eventuallyEq (au p)),
      op, mul_zero]
  · intro p _
    have h : Function.uncurry (promote 1 U) =ᶠ[𝓝 (x, p)] fun _ => 0 := by
      filter_upwards [continuousAt_fst.eventually hu] with y hy
      simp [Function.uncurry, promote, hy]
    simp [liouville, h.fderiv_eq]
  · simp [Coord.einstein, Coord.scalar, hr, ten]

section
variable {P : Panel} {p : Pulse} {t : ℝ × ℝ} {g : SO}

private theorem play_display [DisplayAPI]
    (hd : Display 2 P p G 1 (promote 1 U) t g)
    (hx : P.atFrame t g ≠ 0)
    (hv : ∀ᶠ x in 𝓝 (P.atFrame t g), Sliced (G x) ∧ Profile 1 (U x))
    (hr : p.R t ≠ 0) (hs : ∀ᶠ t in 𝓝 t, p.Solves 0 t) :
    Laws G U (P.atFrame t g) ∧
    (∀ z, p.f t z ≠ 0 → Coord.ricci G (P.atFrame t g) ≠ 0) := by
  have gen := hd.facts
  have hphys := hd.physical hr hs
  have e : exposed G 1 = G := by funext x; simp [exposed]
  have du (q : V 3) : DifferentiableAt ℝ (Function.uncurry U) (P.atFrame t g, q) := by
    have cd : ContDiffAt ℝ ((2 : ℕ):ℕ∞ω)
        (Function.uncurry (demote 1 (promote 1 U))) (P.atFrame t g, q) := by
      refine contDiffAt_demote hx (Stage.nat_le_top _) one_ne_zero
        (fun h => gen.gas _ (fun e => ?_))
      simpa [e] using rad_dir h
    apply (cd.differentiableAt (by decide)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually hv, continuousAt_fst.eventually_ne hx] with y h hy
    exact congrFun (demote_promote hy one_ne_zero h.2).symm _
  have lv := gen.transport hs.self_of_nhds.toLaw
  have op := (operator_zero_iff (gen.metric.differentiableAt (by decide))
    (hv.mono fun _ h => h.1) hx (hv.mono fun _ h => h.2)
    (fun _ _ => du _) 1).mpr lv
  refine ⟨⟨op _, ?_, lv _, by simpa only [e] using hphys.ricci,
    by simpa only [e] using hphys.einstein⟩, by simpa only [e] using hphys.bright⟩
  intro q hq
  rw [transport_sq (du q), op q hq, mul_zero]

variable {σ : ℝ}

structure Plays (L : V 4 → Lamp) (P : Panel) (p : Pulse) (σ : ℝ) (t : ℝ × ℝ) : Prop where
  regular : p.BaseRegular 2 t
  solves : p.Solves 1 t
  nonzero : p.R t ≠ 0
  seen : ∀ g, (L (P.atFrame t g)).Seen (P.atFrame t g) (P.frame t g)
    (p.q t) ((exp (-t.1) / p.R t)^2) σ (fun z => exp (-t.1) * p.f t z)

theorem play [DisplayAPI] {L : V 4 → Lamp}
    (hp : P.RegularAt 3 t g) (h : ∀ᶠ t in 𝓝 t, Plays L P p σ t) :
    Laws (fun x => (L x).mat) (fun x => (L x).root) (P.atFrame t g) ∧
    (∀ z, p.f t z ≠ 0 →
      Coord.ricci (fun x => (L x).mat) (P.atFrame t g) ≠ 0) := by
  have v := h.self_of_nhds
  have head : ContDiffAt ℝ ((2 : ℕ):ℕ∞ω) head2 (center4 t) := contDiff_head2.contDiffAt
  have nh : ∀ᶠ z in 𝓝 (center4 t), Plays L P p σ (head2 z) :=
    head.continuousAt.eventually (by simpa using h)
  have hd : Display 2 P p.physical (fun x => (L x).mat) 1
      (promote 1 (fun x => (L x).root)) t g := by
    refine ⟨le_rfl, hp, v.regular.physical, σ, fun z => exp (-(head2 z).1) / p.R (head2 z), ?_, ?_⟩
    · exact head.fst.neg.exp.div (ContDiffAt.comp _ (by simpa using v.regular.cd_R) head)
        (by simpa using v.nonzero)
    · filter_upwards [nh] with z hz
      have w := hz.seen (g * SO.r (tail2 z))
      refine ⟨?_, w.toView, w.arc.congr (fun _ _ => (p.physical_f _ _).symm)⟩
      change 1 = _ * (exp _ * p.R (head2 z))
      rw [Real.exp_neg]
      field_simp [hz.nonzero]
  have hv : ∀ᶠ x in 𝓝 (P.atFrame t g), Sliced (L x).mat ∧ Profile 1 (L x).root := by
    rw [← hp.nhds (by decide), eventually_map]
    filter_upwards [nh] with z hz
    have w := hz.seen (g * SO.r (tail2 z))
    exact ⟨w.sliced, w.profile⟩
  obtain ⟨eqs, bright⟩ := play_display hd (v.seen g).ne hv
    (mul_ne_zero (Real.exp_ne_zero _) v.nonzero)
    (h.mono fun _ w => w.solves.physical (w.regular.mono (by decide)))
  exact ⟨eqs, fun z hz => bright z (by rw [p.physical_f]; exact mul_ne_zero (Real.exp_ne_zero _) hz)⟩

end
end Lamp

/-! ### The flat core -/

/-- Minkowski panel in the `y < 0` chart, with positive time in the `y < -1`
core. -/
def garden : Panel where
  point t n := tx (exp (-t.1)*(1+1/t.2)) ((exp (-t.1)/(-t.2)) • n)

variable {t : ℝ × ℝ} {k : ℕ∞ω}

theorem smooth_garden (ht : t.2 ≠ 0) (n : V 3) :
    ContDiffAt ℝ k (Function.uncurry garden.point) (t, n) := by
  have he : ContDiffAt ℝ k (fun p => exp (-p.1.1)) (t, n) :=
    contDiffAt_fst.fst.neg.exp
  exact (he.mul (contDiffAt_const.add (contDiffAt_const.div contDiffAt_fst.snd ht))).tx
    ((he.div contDiffAt_fst.snd.neg (neg_ne_zero.mpr ht)).smul contDiffAt_snd)

private theorem gardenPath
    (ht : t.2 ≠ 0) {g : SO} {S Y : ℝ → ℝ} {θ : ℝ → V 3}
    {s y : ℝ} {w : V 2}
    (hs : HasDerivAt S s 0) (hy : HasDerivAt Y y 0)
    (hθ : HasDerivAt θ (SO.up g *ᵥ w) 0)
    (es : S 0 = t.1) (ey : Y 0 = t.2) (eθ : θ 0 = SO.ang g) :
    garden.frame t g *ᵥ pack4 s y w =
      (exp (-t.1) / (-t.2)) •
        tx ((t.2+1)*s+y/t.2) (g.up *ᵥ w + (-s - y/t.2) • g.ang) := by
  have hd := (smooth_garden ht g.ang).differentiableAt_one
  rw [Panel.frame_mulVec hd]
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq _ ((hs.prodMk hy).prodMk hθ)
    (by rw [es, ey, eθ])).unique ?_
  have ne : Y 0 ≠ 0 := ey ▸ ht
  have he := hs.neg.exp
  have hl := he.mul (((hasDerivAt_const _ (1 : ℝ)).div hy ne).const_add (1 : ℝ))
  have hr := (he.div hy.neg (neg_ne_zero.mpr ne)).smul hθ
  refine (hl.tx hr).congr_deriv ?_
  simp only [Pi.div_apply, Pi.neg_apply, es, ey, eθ]
  rw [← tx_smul, smul_add, smul_smul]
  congr 1
  · field_simp; ring
  · congr 2
    field_simp; ring

private theorem lineLt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem frame_garden (ht : t.2 ≠ 0) (g : SO) (s y : ℝ) (w : V 2) :
    garden.frame t g *ᵥ pack4 s y w =
      (exp (-t.1) / (-t.2)) •
        tx ((t.2+1)*s+y/t.2) (g.up *ᵥ w + (-s - y/t.2) • g.ang) :=
  gardenPath ht (lineLt t.1 _) (lineLt t.2 _) (lineLt g.ang _) (by simp) (by simp) (by simp)

theorem view_garden (ht : t.2 ≠ 0) (g : SO) :
    View (eta 4) (garden.frame t g) (-(t.2^2+2*t.2)/2)
      ((exp (-t.1) / (-t.2))^2) (-1) := by
  refine ⟨⟨?_, ?_⟩, sliced_eta _, by norm_num, ?_⟩
  · exact sq_pos_of_ne_zero (div_ne_zero (Real.exp_ne_zero _) (neg_ne_zero.mpr ht))
  · apply bil_ext
    intro v w
    have dot (u v : V 2) (a b : ℝ) :
        (g.up *ᵥ u + a • g.ang) ⬝ᵥ (g.up *ᵥ v + b • g.ang) = u ⬝ᵥ v + a*b := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        SO.ang_dot_up, SO.dot_ang, SO.dot_up, smul_eq_mul]
      rw [dotProduct_comm _ g.ang, SO.ang_dot_up]
      ring
    rw [← pack4_tail2 v, ← pack4_tail2 w, bil_pull, smul_bil, bil_baseMat,
      frame_garden ht, frame_garden ht, bil_smul_left, bil_smul_right, bil_eta_tx, dot,
      ← _root_.mul_assoc, ← sq]
    congr 1
    field_simp; ring
  · change 0 < -1 * (garden.frame t g).col 1 0
    rw [← mulVec_single_one, single_pack4_one, frame_garden ht, ← tx_smul,
      tx_zero, mul_zero, zero_add, div_mul_div_comm, neg_one_mul,
      _root_.mul_one, neg_mul, div_neg, neg_neg, ← sq]
    positivity

theorem regular_garden (ht : t.2 ≠ 0) (g : SO) :
    garden.RegularAt k t g :=
  ⟨smooth_garden ht _, (view_garden ht g).toFrameEq.det⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
