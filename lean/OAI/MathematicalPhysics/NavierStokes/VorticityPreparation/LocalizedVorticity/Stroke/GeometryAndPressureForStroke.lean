module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.LinearAlgebraOfOpticalDepths
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.Calculus.JetBounds.Derivative

/-!
# Geometry and pressure for a stroke

Bundle a view of the lens taken at an instant and record the geometric
bounds we'll use in the pressure estimates. Also establish the noise
estimates. Then prove the pressure estimate itself.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Stroke
open Passive Lens
open scoped FastVector StrokePay

def region (p : Cell) (A : Set R3) : Set R3 :=
  {x | ∃ k, x + perShift p.L k ∈ A}

/-- Snapshot of the winding geometry; in particular, a factorization
of the map `F t` into `B 0 ∘ C 0`. -/
structure Still (p : Cell) (k : Kind) (A : Set R3) (F : Motion) (t : ℝ) extends Depth where
  B : Motion
  C : Motion
  P : ℝ
  cost : P ∈ Icc 1 (p.E ^ strokeTiny)
  basic : toDepth.Basic P (C 0 '' region p A) B 0
  first : Relabel k P C
  factor : F t = B 0 ∘ C 0
  view : toDepth.View p k P A F t (sidePer p.L)

variable {p : Cell} {k : Kind} {A : Set R3} {F : Motion} {t : ℝ}

lemma subset_region : A ⊆ region p A := by
  intro x hx
  exact ⟨0, by simpa⟩

private lemma shift {L : ℝ} {f : R3 → R3} (h : sidePer L f) (x s) :
    f (x + perShift L s) = f x + perShift L s := by
  have a := IsPer.perShift h x s
  rwa [Pi.sub_apply, id_eq, sub_eq_iff_eq_add, Pi.sub_apply, id_eq,
    ← add_assoc, sub_add_cancel] at a

private lemma extend_basic {q : Depth} {P : ℝ} {A' : Set R3}
    (hq : q.Ordered) (h : q.Basic P A F t) (hp : sidePer p.L (F t))
    (hA' : A' ⊆ region p A) :
    q.Basic P A' F t := by
  have rep x s : Replica F t F t x (perShift p.L s) :=
    Filter.Eventually.of_forall fun y => by
      dsimp
      rw [add_comm _ y, shift hp, add_sub_cancel_right]
  refine h.replicate hq le_rfl (fun x => ⟨_, rep x 0⟩) (fun y hy => ?_)
  obtain ⟨s, hs⟩ := hA' hy
  refine ⟨_, rep y s, add_comm _ y ▸ hs, fun x => ⟨_, rep x s, ?_⟩⟩
  rw [add_comm _ x, add_comm _ y, shift hp, shift hp, add_sub_add_right_eq_sub]

lemma still_of_view {q : Depth} {P} (hP : P ∈ Icc 1 (p.E ^ strokeTiny))
    (h : q.View p k P A F t (sidePer p.L)) :
    ∃ r : Still p k A F t, r.toDepth = q := by
  obtain ⟨B, C, b, c, u, v, w⟩ := h.factor
  refine ⟨⟨q, B, C, P, hP, extend_basic h.safe.toOrdered u b ?_, v, w, h⟩, rfl⟩
  rintro _ ⟨x, ⟨s, hs⟩, rfl⟩
  exact ⟨s, _, hs, shift c x s⟩

lemma still_of_frame {P} (hP : P ∈ Icc 1 (p.E ^ strokeTiny))
    (h : Frame p k P A F t) : Nonempty (Still p k A F t) := by
  obtain ⟨_, hq⟩ := h.view
  obtain ⟨q, -⟩ := still_of_view hP hq
  exact ⟨q⟩

namespace Still
variable (q : Still p k A F t)

lemma ord : q.Ordered := q.view.safe.toOrdered

/-! ## Scalar accounting -/

/-- Noise in cells at maximum compression. -/
def θ : ℝ := 1 / (p.V * p.h * q.d)

/-- Inverse length cost for a derivative on the label side. -/
def freq : ℝ := q.m + p.h⁻¹

open Analysis.AsymptoticField
attribute [scoped trop_rule] θ.eq_def freq.eq_def

@[scoped trop_rule] lemma pay_cost : Trop.Trigger q.P
    (1 ≤ q.P ∧ q.P ≤ p.E ^ strokeTiny) := q.cost

@[scoped trop_rule] lemma pay_d : Trop.Trigger q.d
    (0 < q.d ∧ q.d ≤ q.e ∧ q.d * q.e * q.m = 1) :=
  ⟨q.ord.pos, q.ord.le_e, q.ord.det⟩

@[scoped trop_rule] lemma pay_e : Trop.Trigger q.e
    (0 < q.e ∧ q.e ≤ 1) :=
  ⟨q.ord.pos_e, q.ord.le_one⟩

@[scoped trop_rule] lemma pay_m : Trop.Trigger q.m (1 ≤ q.m) := q.ord.one_le

section
variable [StrokeCash p]

@[scoped trop_rule] lemma pay_shear (q : Still p .shear A F t) :
    Trop.Trigger q.m
      (p.h * q.m ≤ p.E ^ (0.000000001 : ℝ) ∧ q.θ ≤ p.E ^ (-1.49999999 : ℝ)) := by
  constructor <;> pay [q.view.safe.shear_m rfl, q.view.safe.round (.inl rfl)]

@[scoped trop_rule] lemma pay_quad (q : Still p .quad A F t) :
    Trop.Trigger q.m
      (p.h * q.m ≤ p.E ^ (0.200000001 : ℝ) ∧ q.θ ≤ p.E ^ (-1.39999999 : ℝ)) := by
  constructor <;> pay [q.view.safe.quad_m rfl, q.view.safe.round (.inr rfl)]

@[scoped trop_rule] lemma pay_heat (q : Still p .heat A F t) :
    Trop.Trigger q.m
      (p.h * q.m ≤ p.E ^ (-76 : ℝ) ∧ q.θ ≤ p.E ^ (0.000000001 : ℝ)) := by
  constructor <;> pay [q.view.safe.heat_m (.inl rfl), q.view.safe.heat_d (.inl rfl)]

@[scoped trop_rule] lemma pay_weak (q : Still p .weak A F t) :
    Trop.Trigger q.m
      (p.h * q.m ≤ p.E ^ (-76 : ℝ) ∧ q.θ ≤ p.E ^ (-4.999999999 : ℝ)) := by
  constructor <;> pay [q.view.safe.heat_m (.inr rfl), q.view.safe.weak_d rfl]

@[scoped trop_rule] lemma pay_any :
    Trop.Trigger q.m
      (p.h * q.m ≤ p.E ^ (0.200000001 : ℝ) ∧
       q.θ ≤ p.E ^ strokeTiny ∧
       p.h * q.m * q.θ ≤ p.E ^ (-1 : ℝ)) := by
  cases k <;> refine ⟨?_, ?_, ?_⟩ <;> pay

end

/-! ## Jacobians -/

lemma factor_apply (x) : F t x = q.B 0 (q.C 0 x) := congrFun q.factor x

lemma factor_D (x) : F.D t x = q.B.D 0 (q.C 0 x) * q.C.D 0 x := by
  rw [← Motion.D_trans, Motion.D, Motion.D, q.factor]
  rfl

lemma factor_B (x) : F.B t x = q.C.B 0 x * q.B.B 0 (q.C 0 x) := by
  rw [← Motion.B_trans, ← Motion.inverse_D, ← Motion.inverse_D, q.factor_D, Motion.D_trans]

lemma no_factor (h : k ≠ .shear) : q.Basic q.P (region p A) F t := by
  have hf := q.factor
  have hb := q.basic
  rw [q.first.trivial h] at hf
  rw [q.first.trivial h, image_id] at hb
  exact hb.weakenFrame q.ord le_rfl Subset.rfl hf

lemma fwd (x) : ‖F.D t x‖ ≤ q.P^2 * q.m := by
  rw [q.factor_D]
  pay [q.first.fwd x, q.basic.fwd (q.C 0 x)]

lemma bwd (x) : ‖F.B t x‖ ≤ q.P^2 * q.m := by
  rw [q.factor_B]
  pay [q.first.bwd x, q.basic.bwd (q.C 0 x)]

lemma cond (x) : ‖F.D t x‖ * ‖F.B t x‖ ≤ q.P^3 * q.m / q.d := by
  rw [q.factor_D, q.factor_B]
  pay [q.first.fwd x, q.first.bwd x, q.basic.cond (q.C 0 x)]

lemma bwd_active_basic (x) (hx : x ∈ q.C 0 '' region p A) :
    ‖q.B.B 0 x‖ ≤ q.P / q.d := by
  rw [← q.ord.stretch_mul_ninv]
  pay [q.basic.ni x hx, q.ord.norm_stretch]

lemma bwd_active {x} (hx : x ∈ region p A) : ‖F.B t x‖ ≤ q.P^2 / q.d := by
  rw [q.factor_B]
  pay [q.first.bwd x, q.bwd_active_basic _ ⟨x, hx, rfl⟩]

variable [StrokeCash p]

lemma dbwd (x) : ‖fderiv ℝ (F.B t) x‖ ≤ q.P * q.freq / q.d := by
  by_cases h : k = .shear
  · pay [q.view.dbwd_shear h x]
  · pay [(q.no_factor h).dbwd x]

/-! ## Noise estimates -/

omit [StrokeCash p] in
private lemma noise_eq : noise p.V F t = p.V⁻¹ • F.B t := rfl

include q in
lemma noise_coarse (x) : ‖noise p.V F t x‖ ≤ p.V ^ (-0.3 : ℝ) := by
  rw [noise_eq, Pi.smul_apply, norm_smul]
  pay [q.bwd x]

include q in
lemma noise_active {x} (hx : x ∈ A) :
    ‖noise p.V F t x‖ ≤ p.h * p.E ^ (0.0000001 : ℝ) := by
  rw [noise_eq, Pi.smul_apply, norm_smul]
  pay [q.bwd_active (subset_region hx)]

include q in
lemma noise_flat (x) : ‖fderiv ℝ (noise p.V F t) x‖ ≤ p.E ^ (-0.9 : ℝ) := by
  rw [noise_eq, fderiv_const_smul_field, Pi.smul_apply, norm_smul]
  by_cases h : k = .shear
  · subst k
    pay [q.view.dbwd_shear rfl x]
  · pay [(q.no_factor h).dbwd x]

lemma noise_heat_flat (q : Still p .heat A F t) (x) :
    ‖fderiv ℝ (noise p.V F t) x‖ ≤ p.E ^ (-20 : ℝ) := by
  rw [noise_eq, fderiv_const_smul_field, Pi.smul_apply, norm_smul]
  pay [(q.no_factor (by decide)).dbwd x]

include q in
lemma noise_crude (x) : jetNorm 2 1 1 (noise p.V F t) x ≤ p.V ^ (20 : ℕ) := by
  exact ((q.view.rough_inv x).const_smul p.V⁻¹).le.trans (by pay)

lemma noise_shear (q : Still p .shear A F t) {x} (hx : x ∈ A) :
    jetNorm 2 1 p.h (noise p.V F t) x ≤ p.h * p.E ^ (-1.49999 : ℝ) := by
  have hr := (q.view.active x hx).scale (a := p.h * q.freq) (by pay)
  exact ((hr.shrink (s := p.h) (by pay)).const_smul p.V⁻¹).le.trans (by pay)

end Still

section

variable [StrokeCash p] {S : Stroke} {P : ℝ}
open scoped Still

/-! ## Higher geometry in heat mode -/

/-- Consequences of the active heating geometry at a given time. -/
structure Plume (p : Cell) (A : Set R3) (F : Motion) (t : ℝ) : Prop where
  forward (k : ℕ) : ∀ x ∈ A, jetSeminorm (k + 1) 2 p.h (F t) x ≤ p.E ^ (-70 : ℝ)
  back (k : ℕ) : JetBoundOn k 2 p.h (F.B t) A p.V
  frozen (k : ℕ) {A₀ : Set R3} : Convex ℝ A₀ → A₀ ⊆ A →
    ∀ {x y}, x ∈ A₀ → y ∈ A₀ → dist x y ≤ p.h * p.E ^ (30 : ℝ) →
      JetBoundAt k 2 (p.h * p.E ^ (30 : ℝ))
        (fun z => (noise p.V F t x).inverse * noise p.V F t z - 1) y (p.E ^ (-40 : ℝ))

lemma Still.plume (q : Still p .heat A F t) : Plume p A F t := by
  have b := q.view.basic (by decide)
  have hr : p.h ≤ (q.P * q.m)⁻¹ := by pay
  refine ⟨?_, ?_, ?_⟩
  · intro n x hx
    have dj := ((b.jac_jet x hx n).shrink hr).mul
      ((JetBoundAt.const _).weaken q.ord.norm_normalize)
    simp only [q.ord.njac_mul_normalize] at dj
    exact jetSeminorm_le_fderiv.trans
      ((mul_le_mul_of_nonneg_left dj.le (le_max_left ..)).trans (by pay))
  · intro n x hx
    have inv := ((JetBoundAt.const _).weaken q.ord.norm_stretch).mul
      ((b.inv_jet x hx n).shrink hr)
    simp only [q.ord.stretch_mul_ninv] at inv
    exact inv.weaken (by pay)
  · intro n A₀ conv sub x y hx hy d
    -- Relative noise cancels the anisotropy, leaving a product of
    -- normalized quantities. Then simply tighten to a shorter length.
    let f := fun z => q.njac F t x * q.ninv F t z - 1
    have eq : (fun z => (noise p.V F t x).inverse * noise p.V F t z - 1) = f := by
      funext z
      unfold f
      rw [inverse_noise_mul (by pay), Depth.ninv_eq, ← mul_assoc, q.ord.njac_mul_normalize]
    rw [eq]
    have rough k : JetBoundOn k 2 ((q.P * q.m)⁻¹) f A₀ (q.P * q.P + 1) := fun z hz =>
      (((JetBoundAt.const _).weaken (b.nj x (sub hx))).mul (b.inv_jet z (sub hz) k)).sub
        ((JetBoundAt.const 1).weaken norm_one.le)
    have val := (rough 1).norm_sub_le (by pay) le_rfl conv hy hx
    have base : f x = 0 := by simp only [f, q.ord.njac_mul_ninv, sub_self]
    rw [base, sub_zero, ← dist_eq_norm y x, dist_comm y x] at val
    exact ((rough n y hy).tighten (by pay) (by pay)).weaken (by pay [val, d])

lemma Plume.frame (h : Frame p .heat P A F t) (cost : P ∈ Icc 1 (p.E ^ strokeTiny)) :
    Plume p A F t :=
  (still_of_frame cost h).some.plume

/-! ## Collect bounds -/

namespace Framed
variable (h : S.Framed p k P A)
include h

omit [StrokeCash p] in
def still (ht : t ∈ Icc S.a S.b) : Still p k A S.F t :=
  (still_of_frame h.cost (h.frame t ht)).some

lemma noise : S.Noise p k A where
  coarse _ ht := (h.still ht).noise_coarse
  active _ ht _ hx := (h.still ht).noise_active hx
  shear e _ ht _ hx := by subst k; exact (h.still ht).noise_shear hx
  heat_flat e _ ht := by subst k; exact (h.still ht).noise_heat_flat
  frozen e x r b hr s _ ht y hy := by
    subst k
    exact ((h.still ht).plume.frozen 0 (convex_closedBall ..) b hy (mem_closedBall_self hr)
      ((mem_closedBall.mp hy).trans s)).norm_le.trans (by pay)

lemma frameOK :
    FrameOK p.V S.F (Icc S.a S.b) (p.V ^ 20) (q0 p ^ 4) where
  v_one := by pay
  v_le := by pay
  speed _ ht x := ((h.frame _ ht).speed x).norm_le.trans (by pay [h.cost.2])
  stretch _ ht x := ((h.still ht).fwd x).trans (by pay)
  crude _ ht := (h.still ht).noise_crude
  flat _ ht x := ((h.still ht).noise_flat x).trans (by unfold q0; pay)

end Framed
end

/-!
# Pressure on a lens

Here is the pressure estimate underlying a stroke. Compare Paper I,
"Velocity induced by packets". As there, we'll use a compact impulse
and bound the pulled gradient of the velocity it induces by a
directional-derivative estimate. This file starts with a physical
impulse; construction of the impulses comes later.

Variant of the argument: we use a slope estimate in the form of
`Depth.Basic.cone`, and a single directional-derivative bound also
for exterior observations. For each observation direction, design a
vector field just on the sources (including the longitudinal
component to match the direction of the observation). No need to
actually extend a Lipschitz direction field across gaps in the
winding. Weigh the direction of the observation according to the
size of the inverse Jacobian *there*: we can use the full global
condition number estimate in the construction.
-/

/-! ## Direction fields -/

namespace Still

variable (q : Still p k A F t)

lemma jet_ninv {B : Motion} {s A'} (h : q.Basic q.P A' B s) {z} (hz : z ∈ A') :
    JetBoundAt 1 1 q.m⁻¹ (q.ninv B s) z (2 * q.P) := by
  constructor
  · exact ((Depth.smooth_ninv ..).of_le (by simp)).contDiffAt
  · rw [jetNorm_one]
    have b := ContinuousLinearMap.opNorm_comp_le
      ((fderiv ℝ (q.ninv B s) z).comp q.stretch) q.normalize
    rw [ContinuousLinearMap.comp_assoc,
      show q.stretch.comp q.normalize = 1 from q.ord.stretch_mul_normalize] at b
    change ‖fderiv ℝ (q.ninv B s) z‖ ≤ _ at b
    pay [h.ni z hz, h.dni z hz, q.ord.norm_normalize, b]

/-- A direction field in the intermediate labels (input of `B 0`).
Start with a constant field `e`. Change just the longitudinal
component to better match physical direction `v`. -/
def path (e v : R3) (z : R3) : R3 :=
  e + (q.ninv q.B 0 z v - q.normalize e) 2 • q.stretch (unitVec 2)

lemma path_diff (e v) : ContDiff ℝ 1 (q.path e v) := by
  have h := (Depth.smooth_ninv q.toDepth q.B 0).of_le (show 1 ≤ _ by simp)
  have g : ContDiff ℝ 1 (fun x => (q.ninv q.B 0 x v - q.normalize e) 2) :=
    (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).contDiff.comp
      ((h.clm_apply contDiff_const).sub contDiff_const)
  exact contDiff_const.add (g.smul contDiff_const)

lemma path_jet {z} (hz : z ∈ q.C 0 '' region p A) {e v}
    (he : ‖e‖ ≤ q.P^2) (hv : ‖v‖ ≤ q.P * q.m) :
    JetBoundAt 1 1 q.m⁻¹ (q.path e v) z (8 * q.P^2) := by
  have h := (q.jet_ninv q.basic hz).clm_apply (.const v)
  have g := (h.sub (.const (q.normalize e))).coord 2
  refine ((JetBoundAt.const e).add (g.smul (.const (q.stretch (unitVec 2))))).weaken ?_
  rw [Depth.stretch_unitVec, norm_smul, LinearIsometryEquiv.norm_map, norm_unitVec,
    Depth.scale_two]
  pay [he, hv, q.ord.norm_normalize]

/-- The longitudinal error vanishes in the normalized frame. -/
lemma path_error (z e v : R3) {a : ℝ} (ha : 0 ≤ a)
    (hz : z ∈ q.C 0 '' region p A)
    (h : ∀ i : Fin 3, i ≠ 2 → ‖(q.ninv q.B 0 z v - q.normalize e) i‖ ≤ a) :
    ‖v - q.B.D 0 z (q.path e v z)‖ ≤ q.P * (3 * a) := by
  let r := q.ninv q.B 0 z v - q.normalize (q.path e v z)
  have b (i : Fin 3) : ‖r i‖ ≤ a := by
    rw [show r = (q.ninv q.B 0 z v - q.normalize e) -
      (q.ninv q.B 0 z v - q.normalize e) 2 • unitVec 2 from by
        rw [sub_sub]
        unfold r path
        rw [map_add, map_smul, q.ord.normalize_stretch_apply]]
    by_cases hi : i = 2
    · simpa [hi]
    · simpa [hi] using h i hi
  have hr := norm_le_three_mul a b
  have eq : q.njac q.B 0 z r = v - q.B.D 0 z (q.path e v z) := by
    unfold r
    rw [map_sub, ← mul_apply_eq_comp,
      q.ord.njac_mul_ninv, one_apply_eq_self,
      ← mul_apply_eq_comp, q.ord.njac_mul_normalize]
  rw [← eq]
  pay [hr, q.basic.nj z hz]

/-- Weight the input direction by the size of the inverse at the
observation point (in intermediate labels), relative to what we'd
expect in the active region. -/
def weight (x : R3) : ℝ := q.d * ‖q.B.B 0 (q.C 0 x)‖

/-- The ray in physical coordinates. -/
def ray (x : R3) : Mat 3 3 :=
  q.weight x • q.B.D 0 (q.C 0 x)

attribute [scoped trop_rule] weight.eq_def

lemma ray_length (x) : ‖q.ray x‖ ≤ q.P * q.m := by
  rw [ray, norm_smul]
  pay [q.basic.cond (q.C 0 x)]

lemma cone {x y} (hy : y ∈ region p A) (i) (u : R3) (hu : ‖u‖ = 1) :
    ‖(q.ninv q.B 0 (q.C 0 y) (q.ray x u) - q.normalize (q.weight x • u)) i‖ ≤
      max 1 (q.scale i) * (q.P * q.m) * dist (F t x) (F t y) := by
  let T := ((EuclideanSpace.proj i).comp (q.ninv q.B 0 (q.C 0 y))).comp
    (q.B.D 0 (q.C 0 x) - q.B.D 0 (q.C 0 y))
  have e : q.normalize u = q.ninv q.B 0 (q.C 0 y) (q.B.D 0 (q.C 0 y) u) := by
    rw [Depth.ninv, ContinuousLinearMap.comp_apply, Motion.B_D_apply]
  rw [ray, smul_apply, map_smul, map_smul, ← smul_sub, e, ← map_sub,
    PiLp.smul_apply, norm_smul, q.factor_apply, q.factor_apply]
  change _ * ‖T u‖ ≤ _
  pay [q.basic.cone (q.C 0 x) _ ⟨y, hy, rfl⟩ i, hu, q.ord.pos_scale i]

/-- We can clip the weight. Its excess is controlled by distance
to any active source: test the cone estimate longitudinally. -/
lemma excess {x y} (hy : y ∈ region p A) :
    q.weight x - min (q.weight x) (q.P^2) ≤ q.P * q.m * dist (F t x) (F t y) := by
  let u := q.axes (unitVec 2)
  let z := q.ninv q.B 0 (q.C 0 y) (q.ray x u)
  have hu : ‖u‖ = 1 := by simp [u]
  have b : z 2 ≤ q.m * q.P^2 :=
    le_trans (le_abs_self _) ((PiLp.norm_apply_le z 2).trans (by
      pay [q.basic.ni _ ⟨y, hy, rfl⟩, q.ray_length x, hu]))
  have a : q.normalize (q.weight x • u) 2 = q.weight x * q.m := by
    rw [map_smul]; simp [Depth.normalize_apply, u]
  have c := q.cone (x := x) hy 2 u hu
  rw [PiLp.sub_apply, a, Depth.scale_two, max_eq_right q.ord.one_le, Real.norm_eq_abs] at c
  rcases le_total (q.weight x) (q.P^2) with h | h
  · rw [min_eq_left h, sub_self]
    pay
  rw [min_eq_right h]
  refine le_of_mul_le_mul_left ?_ (show 0 < q.m by pay)
  linear_combination b + (abs_le.mp c).1

lemma seed (x u : R3) (hu : ‖u‖ = 1) :
    ∃ e : R3, ‖e‖ ≤ q.P^2 ∧
      ∀ y ∈ region p A, ∀ i : Fin 3, i ≠ 2 →
        ‖(q.ninv q.B 0 (q.C 0 y) (q.ray x u) - q.normalize e) i‖ ≤
          2 * q.P * q.m * dist (F t x) (F t y) := by
  let s := min (q.weight x) (q.P^2)
  refine ⟨s • u, by rw [norm_smul]; pay, fun y hy i hi => ?_⟩
  rw [← sub_add_sub_cancel (q.ninv _ _ _ _) (q.normalize (q.weight x • u)),
    PiLp.add_apply, ← map_sub (q.normalize) (q.weight x • u), ← sub_smul,
    map_smul _ (q.weight x - s), PiLp.smul_apply]
  have a : 0 ≤ q.weight x - s := sub_nonneg.mpr (min_le_left ..)
  refine (norm_add_le ..).trans ?_
  rw [norm_smul]
  pay [a, q.excess (x := x) hy, q.ord.coord_scale i u, q.cone (x := x) hy i u hu, hu,
    q.ord.pos_scale i, q.ord.scale_le_e hi]

/-- So to estimate the pulled velocity derivative it'll suffice to
test on ray directions. -/
lemma from_ray (x) (T : R3 →L[ℝ] C3) :
    ‖F.B t x‖ * ‖T.comp (F.D t x)‖ ≤
      q.P^2 / q.d * ‖T.comp (q.ray x)‖ := by
  rw [q.factor_D, q.factor_B, ray, ContinuousLinearMap.comp_smul, norm_smul]
  let U := T.comp (q.B.D 0 (q.C 0 x))
  change _ * ‖U.comp (q.C.D 0 x)‖ ≤ _
  pay [U.opNorm_comp_le (q.C.D 0 x), q.first.fwd x, q.first.bwd x]

/-- The physical field imitating a ray direction on sources.
All three guarantees (error, divergence and cost on pullback)
will be used in integrating by parts. -/
lemma ray_lift [StrokeCash p] (x u : R3) (hu : ‖u‖ = 1) :
    ∃ Y : R3 → R3, ContDiff ℝ 1 Y ∧
      ∀ y ∈ region p A,
        ‖q.ray x u - Y (F t y)‖ ≤
          p.E ^ (1e-7 : ℝ) * q.m * dist (F t x) (F t y) ∧
        |coordDivergence Y (F t y)| ≤ p.E ^ (1e-7 : ℝ) * q.m ∧
        ‖F.B t y (Y (F t y))‖ ≤ p.E ^ (1e-7 : ℝ) := by
  obtain ⟨e, he, hg⟩ := q.seed x u hu
  refine ⟨_, q.B.symm.contDiff_pullVec 0 (q.path_diff e (q.ray x u)), ?_⟩
  intro y hy
  rw [Motion.coordDivergence_pullVec _ _ (q.path_diff _ _), q.factor_apply y,
    Motion.pullVec_symm_apply, ofRealMat_real, Function.comp_apply, Motion.symm_apply_apply]
  have hz := mem_image_of_mem (q.C 0) hy
  have hj := q.path_jet (v := q.ray x u) hz he (by pay [hu, q.ray_length x])
  refine ⟨?_, ?_, ?_⟩
  · rw [← q.factor_apply y]
    pay [q.path_error _ _ _ (by pay) hz (hg y hy)]
  · have d := (hj.coordDivergence (k := 0) (by pay)).norm_le
    simp only [pdCost, Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_ofNat] at d
    pay [d]
  · rw [q.factor_B, mul_apply_eq_comp, Motion.B_D_apply]
    pay [hj.norm_le, q.first.bwd y]

end Still

/-! ## Logarithmic cutoffs -/

class KernelCash (p : Cell) : Prop extends StrokeCash p where
  impulse : impulseC ≤ p.E ^ strokeTiny
  direction : directionC ≤ p.E ^ strokeTiny
  shell : shellC 3 * newtonC ≤ p.E ^ strokeTiny

open Analysis.AsymptoticField Filter in
lemma eventually_kernelCash [Scale] {p : RepresentativeSequence Cell} (hp : StrokeScale p) :
    Ev i, KernelCash (p i) := by
  have h : 0 < strokeTiny := by unfold strokeTiny; positivity
  filter_upwards [hp.cash, hp.large.huge impulseC h, hp.large.huge directionC h,
    hp.large.huge (shellC 3 * newtonC) h] with _ h1 h2 h3 h4 using ⟨h2, h3, h4⟩

def cutoff (p : Cell) (τ : ℝ) : ℝ := p.V ^ (-1e6 : ℝ) * τ ^ (10 : ℝ)

/-- Time loss used once for a compact impulse, once for
turning the impulse into a velocity. -/
def tw (τ : ℝ) : ℝ := τ ^ (-(1/16) : ℝ)

namespace Still
attribute [scoped trop_rule] cutoff.eq_def tw.eq_def transient.eq_def
end Still
open scoped Still

lemma log_cutoff [StrokeCash p] {τ D : ℝ}
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hD₀ : cutoff p τ ≤ D) (hD : D ≤ p.V) :
    0 ≤ Real.log (D / cutoff p τ) ∧
    Real.log (D / cutoff p τ) ≤ p.E ^ strokeTiny * tw τ := by
  refine ⟨Real.log_nonneg (by pay), ?_⟩
  have hl := Real.log_le_rpow_div (by pay : 0 ≤ τ⁻¹) (by pay : 0 < (1/16:ℝ))
  calc
    _ ≤ Real.log (p.V ^ (2e6 : ℝ) * τ⁻¹ ^ (10 : ℝ)) :=
      Real.log_le_log (by pay) (by pay)
    _ ≤ _ := by
      rw [Real.log_mul (by pay) (by pay), Real.log_rpow (by pay),
        Real.log_rpow (by pay)]
      pay

lemma sees [StrokeCash p] {u : VF} {x} : SeesAtMost p.L p.L u x := .inl (by constructor <;> pay)

/-! ## Velocity bounds -/

/-- Price of a velocity perturbation: field itself in physical
coordinates, derivative after pulling to stroke labels. -/
structure Kick (q : Still p k A F t) (τ : ℝ) (u : VF) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  size (x) : ‖u x‖ ≤ M
  derivative (x) :
    ‖fderiv ℝ (pullVec (F t) u) x‖ ≤ M * (q.freq / q.d) * transient τ

variable {q : Still p k A F t} {τ M : ℝ}

namespace Kick

variable {u v : VF} {N : ℝ}

lemma nonneg (h : Kick q τ u M) : 0 ≤ M := (norm_nonneg _).trans (h.size 0)

lemma add (h : Kick q τ u M) (g : Kick q τ v N) : Kick q τ (u+v) (M+N) where
  smooth := h.smooth.add g.smooth
  size x := (norm_add_le ..).trans (add_le_add (h.size x) (g.size x))
  derivative x := by
    rw [pullVec_add, fderiv_add
      ((F.contDiff_pullVec t h.smooth).differentiable (by simp) x)
      ((F.contDiff_pullVec t g.smooth).differentiable (by simp) x), add_mul, add_mul]
    exact (norm_add_le ..).trans (add_le_add (h.derivative x) (g.derivative x))

variable [StrokeCash p]

lemma weaken (h : Kick q τ u M) (ht : 0 < τ) (hM : M ≤ N) : Kick q τ u N where
  smooth := h.smooth
  size x := (h.size x).trans hM
  derivative x := by pay [h.derivative x, h.nonneg, ht, hM]

lemma small (ht : 0 < τ) (ht1 : τ ≤ 1)
    (h : ContDiff ℝ 1 u) (hM : ∀ x, ‖u x‖ ≤ M)
    (hd : ∀ x, ‖fderiv ℝ u x‖ ≤ M * transient τ) :
    Kick q τ u (p.E ^ (1e-8 : ℝ) * M) where
  smooth := h
  size x := by pay [hM x]
  derivative x := by
    pay [F.norm_fderiv_pullVec' t (h.differentiable (by simp) (F t x)),
      q.dbwd x, q.cond x, hM (F t x), hd (F t x), ht, ht1]

lemma active (h : Kick q τ u M) (ht : 0 < τ) (ht1 : τ ≤ 1) {x} (hx : x ∈ A) :
    jetNorm 1 1 p.h (pullVec (F t) u) x ≤
      p.E ^ (1e-8 : ℝ) * M * (p.h * q.freq / q.d) * transient τ := by
  rw [jetNorm_one]
  pay [ht, ht1, F.norm_pullVec t u x, h.size (F t x), h.derivative x,
    q.bwd_active (subset_region hx)]

end Kick

section Rough

variable [KernelTheory] [cash : KernelCash p]

lemma bs_size {f : VF} (h : ∀ x, ‖f x‖ ≤ M) (x) :
    ‖biotSavart p.L f x‖ ≤ p.E ^ (1e-8 : ℝ) * M := by
  rw [biotSavart_eq_conv]
  pay [bsKernel_bound.norm_conv_le zero_lt_one (by pay) (sees (p := p) (x := x))
    (fun y _ => h y), h x, cash.shell]

/-- Bookkeeping scale for very crude physical derivatives.
For pressure we only pay a log loss in such a scale. -/
def nano (p : Cell) (τ : ℝ) : ℝ := p.V ^ (-6000 : ℝ) * τ

namespace Still
attribute [scoped trop_rule] nano.eq_def
end Still

lemma derivative_bs_rough {f : VF} (ht : 0 < τ) (ht1 : τ ≤ 1)
    (j : JetBoundOn 1 1 (nano p τ) f univ M) (x) :
    ‖fderiv ℝ (biotSavart p.L f) x‖ ≤ p.E ^ (1e-8 : ℝ) * M * transient τ := by
  have g (y) : dist (f x) (f y) ≤ (M / nano p τ) * dist x y ^ (1 : ℝ) := by
    rw [Real.rpow_one, dist_eq_norm, dist_eq_norm]
    exact j.norm_sub_le (by pay) le_rfl convex_univ trivial trivial
  rw [biotSavart_eq_conv]
  have b := (bsKernel_bound.log_bound j.contDiff.continuous (sees (p := p)) (r := cutoff p τ)
    (by pay) (by pay) (fun y _ => (j y trivial).norm_le) zero_lt_one (fun y _ => g y)).2
  rw [← directionC] at b
  pay [b, cash.direction, (j x trivial).nonneg, ht, ht1,
    log_cutoff (p := p) (D := p.L) ht ht1 (by pay) (by pay)]

lemma bs_rough {f : VF} (ht : 0 < τ) (ht1 : τ ≤ 1)
    (j : JetBoundOn 1 1 (nano p τ) f univ M) :
    Kick q τ (biotSavart p.L f) (p.E ^ (1e-7 : ℝ) * M) :=
  (Kick.small ht ht1 (contDiff_biotSavart (k := 1) j.contDiff (.inl (by pay)))
    (bs_size (fun y => (j y trivial).norm_le)) (derivative_bs_rough ht ht1 j)).weaken ht
      (by pay [(j 0 trivial).nonneg])

end Rough

/-! ## The impulse estimate -/

/-- A suitable physical impulse. The key estimate is `label`,
controlling derivatives in *labels*. On the right norms are measured
in the physical vector space.

`τ` is any short time (e.g. elapsed time if the derivative bounds
come from parabolic smoothing); we allow small-power losses there. -/
structure Prepared (q : Still p k A F t) (τ : ℝ) (b : VF) (M : ℝ) : Prop where
  time : 0 < τ
  short : τ ≤ 1
  smooth : ContDiff ℝ 1 b
  label : JetBoundOn 1 1 (q.freq⁻¹ / tw τ) (b ∘ F t) univ M
  crude : JetBoundOn 1 1 (nano p τ) (curl b) univ (p.V ^ (100 : ℝ) * M)

namespace Prepared
variable {b : VF} (h : Prepared q τ b M)
include h

lemma size (y) : ‖b y‖ ≤ M := by
  obtain ⟨z, rfl⟩ := (F.bijective t).surjective y
  exact (h.label z trivial).norm_le

lemma nonneg : 0 ≤ M := (norm_nonneg _).trans (h.size 0)

lemma value [ImpulseTheory] [cash : KernelCash p] (y) :
    ‖biotSavart p.L (curl b) y‖ ≤ p.E ^ (1e-7 : ℝ) * M := by
  have g := biotSavart_curl_value h.smooth (sees (p := p) (x := y)) (r := cutoff p 1)
    (by pay) (by pay) (fun y _ => h.size y) (fun y _ => (h.crude y trivial).norm_le)
  pay [g, h.nonneg, cash.direction,
    log_cutoff (p := p) (D := p.L) zero_lt_one le_rfl (by pay) (by pay)]

variable [ImpulseTheory] [cash : KernelCash p]

/-- Directional derivative of the velocity projected from
a suitable physical impulse. -/
lemma ray_derivative (hs : ∀ z, b (F t z) ≠ 0 → z ∈ region p A) (x) :
    ‖(fderiv ℝ (biotSavart p.L (curl b)) (F t x)).comp (q.ray x)‖ ≤
      p.E ^ (1e-6 : ℝ) * M * q.freq * transient τ := by
  have ht := h.time
  have h1 := h.short
  have hm := h.nonneg
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by pay) fun u hu => ?_
  obtain ⟨Y, ys, yc⟩ := q.ray_lift x u hu
  rw [ContinuousLinearMap.comp_apply]
  let W := M * p.V ^ (1e4 : ℝ) / τ
  let K := p.E ^ (1e-7 : ℝ) * q.m
  let N := p.E ^ (1e-7 : ℝ) * M * q.freq * tw τ
  have props : tsupport b ⊆ {y |
      (‖q.ray x u - Y y‖ ≤ K * dist (F t x) y ∧ |coordDivergence Y y| ≤ K) ∧
      ‖fderiv ℝ b y (Y y)‖ ≤ N} := by
    refine closure_minimal ?_ ?_
    · intro y hy
      obtain ⟨z, rfl⟩ := (F.bijective t).surjective y
      obtain ⟨r, d, k⟩ := yc z (hs z hy)
      refine ⟨⟨r, d⟩, ?_⟩
      rw [← F.D_B_apply t z (Y (F t z)), Motion.D,
        ← ContinuousLinearMap.comp_apply, ← fderiv_comp z
          (h.smooth.differentiable (by simp) _) (F.diff t z)]
      pay [k, (h.label z trivial).fderiv_le (by pay) le_rfl, ht, hm]
    · rw [ofPred_and, ofPred_and]
      refine IsClosed.inter (.inter ?_ ?_) ?_
      · exact isClosed_le (continuous_const.sub ys.continuous).norm
          (continuous_const.mul (continuous_const.dist continuous_id))
      · exact isClosed_le (contDiff_coordDivergence ys (k := 0)
          (by simp)).continuous.abs continuous_const
      · exact isClosed_le ((h.smooth.continuous_fderiv (by simp)).clm_apply
          ys.continuous).norm continuous_const
  refine (biotSavart_curl_direction h.smooth h.crude.contDiff ys sees
    (r := cutoff p τ) (by pay) (by pay) (fun y _ => h.size y)
    (W := W) (fun y _ => ?_) (A := K) (N := N)
    (by pay) (by pay) (fun y hy => (props hy.2).1)
    (.inl fun y hy => (props hy.2).2)).trans ?_
  · unfold W
    pay [q.ray_length x, hu, (h.crude y trivial).fderiv_le (by pay) le_rfl, ht, hm]
  · unfold W
    pay [log_cutoff (p := p) (D := p.L) ht h1 (by pay) (by pay),
      cash.direction, ht, h1, hm]

lemma kick (hs : ∀ z, b (F t z) ≠ 0 → z ∈ region p A) :
    Kick q τ (biotSavart p.L (curl b)) (p.E ^ (1e-5 : ℝ) * M) := by
  have reg := contDiff_biotSavart (k := 1) h.crude.contDiff (.inl (show 0 < p.L by pay))
  refine ⟨reg, fun y => by pay [h.value y, h.nonneg], fun x => ?_⟩
  refine (F.norm_fderiv_pullVec t (reg.differentiable (by simp) _)).trans ?_
  pay [q.from_ray x (fderiv ℝ (biotSavart p.L (curl b)) (F t x)),
    h.ray_derivative hs x, h.value (F t x), q.dbwd x, h.time, h.short, h.nonneg]

end Prepared

namespace Still

variable (q : Still p k A F t) [StrokeCash p]

include q in
lemma hjet_inv (y) :
    jetSeminorm 2 1 (p.V ^ (-20 : ℝ)) (F.symm t) y ≤ p.V ^ (-2 : ℝ) := by
  let r := p.V ^ (-20 : ℝ)
  have hD (y) : fderiv ℝ (F.symm t) y = F.B t (F.symm t y) := by
    rw [Motion.B, Motion.apply_symm_apply, Motion.D]
  have h1 : jetSeminorm 1 1 r (F.symm t) y ≤ 1 := by
    refine (jetSeminorm_le_fderiv (k := 0)).trans ?_
    rw [jetNorm_zero_order, hD]
    pay [q.bwd (F.symm t y)]
  have c := ((q.view.rough_inv (F.symm t y)).order (by decide : 1 ≤ 2)).comp'
    ((F.symm.smooth_at t).of_le (by simp)).contDiffAt h1
  refine (jetSeminorm_le_fderiv (k := 1)).trans ?_
  rw [funext hD]
  pay [c.le]

end Still

/-- Convenience for the quadratic pressure approximation,
where the impulse comes with good second-jet bounds, but on
a finer label scale. -/
lemma leray [ImpulseTheory] [KernelCash p] :
    LerayEstimate p := by
  intro A P F t depth cost view b reg supp M jets x hx
  obtain ⟨q, rfl⟩ := still_of_view cost view
  have hm := (jets x (mem_univ x)).nonneg
  let N := p.E ^ (0.3 : ℝ) * M / (p.h * q.freq)
  have hp : Prepared q 1 b N := {
    time := zero_lt_one
    short := le_rfl
    smooth := reg.of_le (by simp)
    label z hz := by
      have h := ((jets z hz).order (by decide : 1 ≤ 2)).scale
        (a := p.E ^ (0.3 : ℝ) / (p.h * q.freq)) (by pay)
      exact (h.shrink (by pay)).weaken (by pay [hm])
    crude y _ := by
      have h := (jets (F.symm t y) trivial).comp'
        ((F.symm.smooth_at t).of_le (by decide)).contDiffAt
        ((q.hjet_inv y).trans (by pay))
      simp only [Function.comp_apply, Motion.apply_symm_apply] at h
      refine ((h.curl (k := 1) (by pay)).shrink (by pay)).weaken ?_
      simp [pdCost]
      pay [hm] }
  exact ((hp.kick supp).active zero_lt_one le_rfl hx).trans (by pay [hm])

end VorticityPreparation.LocalizedVorticity.Stroke

end

end OAI.MathematicalPhysics.NavierStokes
