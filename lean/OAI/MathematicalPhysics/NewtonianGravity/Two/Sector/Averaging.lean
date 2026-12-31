module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import OAI.MathematicalPhysics.NewtonianGravity.Two.Sector.CK
import OAI.MathematicalPhysics.NewtonianGravity.Two.Watson
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Exponentially accurate profiles using Hamiltonian exactness (W4)

Rather than constructing a normal form of exponential accuracy and then
solving in its integrable part, we average directly for the required
approximate solution. Exactness is the key to working on the full
two-root disks.

This file has two parts: loop calculus and the averaging construction.

### Guide to the construction

See `Quasi` for context and the equations.
Variables `u=(x,p)`. Write `D=(p²-w²)/2`, `d=D⁴`, `s = scale d` scaling the
action coordinate. We want a trajectory profile `Y`, a loop depending
on `p`, such that `X=sY` approximately solves

    X' - (k D²)⁻¹ ∂X = s G,

where `'` is p-derivative, `∂` is reference-phase derivative, `G=G(u,Y)` is read
pointwise at the loop phase (`run`). Equivalently the error `r` defined
by

    s r = X' - (k D²)⁻¹ ∂X - s G

should be small. Explanations use `kD ≠ 0`; we are working locally.

By Hamiltonian exactness `s G` respects an action constraint

    avgA X = (1/2) pair X (∂X)

on loops (`pair` = average skew pairing; `avgA` = average action component).
Namely it has zero infinitesimal effect on left minus right (see
`Skew.Tangent`); so does the phase derivative term by periodicity.
See `Quasi` for the geometric meaning. We use this to handle a difficulty:
integrating an RHS from `p=w`, even one divisible by `d`, is not a priori
enough to get a result divisible by `d` on a disk also containing `p=-w`.
Instead of integrating for the mean action we exactly enforce the constraint.

Put unknowns `y=(h,n)`, a loop and a vector (all depend on p), and

    Y = (0,n) + d z,      ∂z = k h°

with oscillatory part `h°=h−avg h`. We fix the constant in `z` exactly
to enforce the constraint (`Skew.correct`). By preliminary averaging,
`G = (0,f) + d J` for `f(u,n)` phase-independent, `J` analytic in
`(u,y)`. Compute

    s⁻¹ X' = (0,n') + D² [4pD S₂ z + D² z']
    (k D²)⁻¹ ∂Y = D² h°

where `S₂=scale 2`. So if we take

    Φ = 4pD S₂ z + D² z' - D² J
    Ψ = f - D² (avg h)₂,

we have

    r = D² (Φ-h) + (0,n'-Ψ)

modulo a constant in the action direction. By tangency of `s r` to
the constraint, the missing constant is controlled as well
(`Skew.control`).

Finally `Φ` and `Ψ` fit the CK iteration, analytic right through
the roots with the right derivative weight `D²`. Its errors
`Φ-h`, `n'-Ψ` are exponentially small, giving just the required
profiles.

**Main result**: `Exact.disk`.
-/

/-!
# Loop calculus for W4

We will use loops on the phase circle. Includes the mean and primitive,
the integrated skew pairing, and a chain rule for diagonal evaluation.
-/

noncomputable section

open Set Filter
open scoped Topology Real

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

open scoped CB OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## Turning around a loop -/

/-- `T` is the phase derivative of `X`. -/
@[expose] public def Turns {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X T : Loop E) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun r : ℝ => X r) (T t) t

variable {E F : Type} [CB E] [CB F]

public lemma diagonal {x : ℝ → Loop E} {t : ℝ} {d T}
    (hx : HasDerivAt x d t) (ht : Turns (x t) T) (ψ : ℝ) :
    HasDerivAt (fun r => x r ((r + ψ : ℝ) : Phase))
      ((d + T) ((t + ψ : ℝ) : Phase)) t := by
  let phase (r : ℝ) : Phase := ((r + ψ : ℝ) : Phase)
  have hp : Continuous phase :=
    (AddCircle.continuous_mk' _).comp (continuous_id.add continuous_const)
  have hd : HasDerivAt (fun r => x t (phase r)) (T (phase t)) t := by
    have h := HasDerivAt.scomp (h := fun r => r + ψ) t (ht _)
      ((hasDerivAt_id' t).add_const ψ)
    rw [one_smul] at h
    exact h
  rw [hasDerivAt_iff_tendsto_slope] at hx hd ⊢
  refine ((hx.eval ((hp.tendsto t).mono_left nhdsWithin_le_nhds)).add hd).congr
    (fun r => ?_)
  rw [slope_def_module, ContinuousMap.smul_apply, ContinuousMap.sub_apply, slope_def_module,
    slope_def_module, ← smul_add, sub_add_sub_cancel]

/-- Constant loop. -/
@[expose] public def pureLoop : E →L[ℂ] Loop E :=
  ContinuousLinearMap.const ℂ Phase

public lemma pureLoop_apply (x : E) (t : Phase) : pureLoop x t = x := rfl

public lemma pureLoop_le (x : E) : ‖pureLoop x‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun _ => le_rfl)

@[expose] public def mapLoop (L : E →L[ℂ] F) : Loop E →L[ℂ] Loop F :=
  L.compLeftContinuous ℂ Phase

namespace Turns

variable {X T : Loop E}

public lemma map (h : Turns X T) (L : E →L[ℂ] F) :
    Turns (mapLoop L X) (mapLoop L T) :=
  fun t => (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h t)

public lemma smul (h : Turns X T) (c : ℂ) : Turns (c • X) (c • T) :=
  h.map (c • ContinuousLinearMap.id ℂ E)

public lemma const_add (h : Turns X T) (a : E) : Turns (pureLoop a + X) T :=
  fun t => (h t).const_add a

end Turns

/-! ## Integration and mean -/

open MeasureTheory

private lemma cont (X : Loop E) : Continuous (fun t : ℝ => X t) :=
  X.continuous.comp (AddCircle.continuous_mk' _)

private lemma int (X : Loop E) {a b : ℝ} :
    IntervalIntegrable (fun t : ℝ => X t) volume a b :=
  (cont X).intervalIntegrable a b

private def quadLin (t : ℝ) : Loop E →ₗ[ℂ] E where
  toFun X := ∫ s : ℝ in 0..t, X s
  map_add' X Y := intervalIntegral.integral_add (int X) (int Y)
  map_smul' c X := intervalIntegral.integral_smul c (fun s : ℝ => X s)

private lemma bound (t : ℝ) (X : Loop E) : ‖quadLin t X‖ ≤ |t| * ‖X‖ := by
  rw [mul_comm]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ _ => X.norm_coe_le_norm _)).trans (by rw [sub_zero])

private def quad (t : ℝ) : Loop E →L[ℂ] E :=
  (quadLin t).mkContinuous _ (bound t)

/-- Loop mean. -/
public def avg : Loop E →L[ℂ] E :=
  (2 * π)⁻¹ • quad (2 * π)

private lemma quad_period (X : Loop E) : quad (2 * π) X = (2 * π) • avg X :=
  (smul_inv_smul₀ Real.two_pi_pos.ne' _).symm

private lemma period_inj {x y : E} (h : (2 * π) • x = (2 * π) • y) : x = y :=
  smul_right_injective E Real.two_pi_pos.ne' h

public lemma avg_le (X : Loop E) : ‖avg X‖ ≤ ‖X‖ := by
  have h : ‖quad (2 * π) X‖ ≤ |2 * π| * ‖X‖ := bound _ X
  rw [quad_period, norm_smul, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] at h
  exact le_of_mul_le_mul_left h Real.two_pi_pos

public lemma avg_pure (x : E) : avg (pureLoop x) = x := by
  apply period_inj
  rw [← quad_period]
  change (∫ _ : ℝ in 0..2 * π, x) = _
  rw [intervalIntegral.integral_const, sub_zero]

public lemma avg_map (L : E →L[ℂ] F) (X : Loop E) :
    avg (mapLoop L X) = L (avg X) := by
  apply period_inj
  rw [← quad_period, ← L.map_smul_of_tower, ← quad_period]
  exact L.intervalIntegral_comp_comm (int X)

public lemma avg_exact {X : Loop E} (y : ℝ → E)
    (hy : y (2 * π) = y 0) (hd : ∀ t : ℝ, HasDerivAt y (X t) t) : avg X = 0 := by
  apply period_inj
  rw [← quad_period, smul_zero]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (int X)).trans (sub_eq_zero.mpr hy)

public lemma Turns.zero {X T : Loop E} (h : Turns X T) : avg T = 0 :=
  avg_exact _ (by rw [AddCircle.coe_period, AddCircle.coe_zero]) h

/-! ## Oscillatory part and primitive -/

@[expose] public def osc : Loop E →L[ℂ] Loop E :=
  ContinuousLinearMap.id _ _ - pureLoop.comp avg

public lemma osc_def (X : Loop E) : osc X = X - pureLoop (avg X) := rfl

public lemma avg_osc (X : Loop E) : avg (osc X) = 0 := by
  rw [osc_def, map_sub, avg_pure, sub_self]

private lemma quad_per {X : Loop E} (hz : avg X = 0) :
    Function.Periodic (fun t => quad t X) (2 * π) := by
  intro t
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := t)
    (fun r : ℝ => X r) (2 * π)
  simp only [AddCircle.coe_add_period, zero_add] at h
  calc
    quad (t + 2 * π) X =
        quad (2 * π) X + ∫ r : ℝ in 2 * π..t + 2 * π, X r :=
      (intervalIntegral.integral_add_adjacent_intervals (int X) (int X)).symm
    _ = quad t X := by
      rw [quad_period, hz, smul_zero, zero_add, ← h]
      rfl

private lemma d_quad (X : Loop E) (t : ℝ) :
    HasDerivAt (fun s => quad s X) (X t) t :=
  intervalIntegral.integral_hasDerivAt_right (int X)
    ((cont X).stronglyMeasurableAtFilter _ _) (cont X).continuousAt

private def lifted (X : Loop E) : Loop E where
  toFun := (quad_per (avg_osc X)).lift
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    (continuous_iff_continuousAt.mpr (fun t => (d_quad (osc X) t).continuousAt))

private def liftedLin : Loop E →ₗ[ℂ] Loop E where
  toFun := lifted
  map_add' X Y := ContinuousMap.ext (by
    intro t
    obtain ⟨s, -, rfl⟩ := AddCircle.eq_coe_Ico t
    exact map_add ((quad s).comp osc) X Y)
  map_smul' c X := ContinuousMap.ext (by
    intro t
    obtain ⟨s, -, rfl⟩ := AddCircle.eq_coe_Ico t
    exact map_smul ((quad s).comp osc) c X)

private def liftedCont : Loop E →L[ℂ] Loop E :=
  liftedLin.mkContinuous (2 * π * ‖osc (E := E)‖) (by
    intro X
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro t
    obtain ⟨s, hs, rfl⟩ := AddCircle.eq_coe_Ico t
    apply (bound s (osc X)).trans
    rw [abs_of_nonneg hs.1, mul_assoc]
    exact mul_le_mul hs.2.le (osc.le_opNorm _) (norm_nonneg _) Real.two_pi_pos.le)

/-- The mean-zero primitive (of the oscillatory part). -/
public def primitive : Loop E →L[ℂ] Loop E :=
  osc.comp liftedCont

public lemma avg_primitive (X : Loop E) : avg (primitive X) = 0 := avg_osc _

public lemma turns_primitive (X : Loop E) : Turns (primitive X) (osc X) :=
  fun t => (d_quad _ t).sub_const _

/-! ## Integrated skew pairing -/

public structure Skew (E : Type) [CB E] where
  ω : E →L[ℂ] E →L[ℂ] ℂ
  skew x y : ω x y = -ω y x

namespace Skew

variable (K : Skew E)

@[expose] public def pointwise (X Y : Loop E) : Loop ℂ :=
  ⟨fun t => K.ω (X t) (Y t), (K.ω.continuous.comp X.continuous).clm_apply Y.continuous⟩

/-- Mean skew pairing. -/
public def pair : Loop E →L[ℂ] Loop E →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ _ _ _ avg).comp <|
    ContinuousMap.clmApplyL.comp (K.ω.compLeftContinuous ℂ Phase)

public lemma pair_def (X Y : Loop E) : K.pair X Y = avg (K.pointwise X Y) := by
  let f := K.ω.compLeftContinuous ℂ Phase X
  exact congrArg (⇑avg) (ContinuousMap.ext (ContinuousMap.clmApply_apply f Y))

public lemma flip (X Y : Loop E) : K.pair X Y = -K.pair Y X := by
  rw [pair_def, pair_def, ← map_neg]
  exact congrArg (⇑avg) (ContinuousMap.ext (fun _ => K.skew _ _))

public lemma alt (X : Loop E) : K.pair X X = 0 := by
  vector [K.flip X X]

public lemma pure_zero {Y : Loop E} (h : avg Y = 0) (x : E) :
    K.pair (pureLoop x) Y = 0 := by
  rw [pair_def]
  change avg (mapLoop (K.ω x) Y) = 0
  rw [avg_map, h, map_zero]

public lemma parts {X Y T U : Loop E} (hx : Turns X T) (hy : Turns Y U) :
    K.pair X U = K.pair Y T := by
  rw [K.flip Y T, eq_neg_iff_add_eq_zero, pair_def, pair_def, ← map_add]
  refine avg_exact (fun t => K.ω (X t) (Y t)) ?_ ?_
  · rw [AddCircle.coe_period, AddCircle.coe_zero]
  intro t
  exact ((K.ω.isBoundedBilinearMap.hasFDerivAt _).restrictScalars ℝ).comp_hasDerivAt t
    ((hx t).prodMk (hy t))

end Skew

/-! ## Action and scaling -/

variable {B : Type} [CB B]

@[expose] public section

/-- Loop constant in the action direction. -/
def pureA : ℂ →L[ℂ] Loop (V B) :=
  pureLoop.comp (ContinuousLinearMap.inl ℂ ℂ B)

/-- Loop constant in the other directions. -/
def pureB : B →L[ℂ] Loop (V B) :=
  pureLoop.comp (ContinuousLinearMap.inr ℂ ℂ B)

/-- First component of mean. -/
def avgA : Loop (V B) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ B).comp avg

def rescale (d : ℂ) : Loop (V B) →L[ℂ] Loop (V B) :=
  mapLoop (scale d)

lemma pure_split (x : V B) : pureLoop x = pureA x.1 + pureB x.2 :=
  ContinuousMap.ext (fun _ => Prod.ext (add_zero _).symm (zero_add _).symm)

lemma pureA_le (x : ℂ) : ‖pureA (B := B) x‖ ≤ ‖x‖ :=
  (pureLoop_le (x, (0 : B))).trans
    (max_le le_rfl (by rw [norm_zero]; exact norm_nonneg _))

lemma pureB_le (x : B) : ‖pureB x‖ ≤ ‖x‖ :=
  (pureLoop_le ((0 : ℂ), x)).trans
    (max_le (by rw [norm_zero]; exact norm_nonneg _) le_rfl)

lemma avgA_le (X : Loop (V B)) : ‖avgA X‖ ≤ ‖X‖ :=
  (le_max_left _ _).trans (avg_le X)

lemma avgA_pureA (x : ℂ) : avgA (pureA (B := B) x) = x :=
  congrArg Prod.fst (avg_pure _)

lemma avgA_pureB (x : B) : avgA (pureB x) = 0 :=
  congrArg Prod.fst (avg_pure _)

lemma avg_rescale (d : ℂ) (X : Loop (V B)) : avg (rescale d X) = scale d (avg X) :=
  avg_map _ _

lemma avgA_rescale (d : ℂ) (X : Loop (V B)) : avgA (rescale d X) = d * avgA X :=
  congrArg Prod.fst (avg_rescale d X)

lemma rescale_le {d : ℂ} (hd : ‖d‖ ≤ 1) (X : Loop (V B)) :
    ‖rescale d X‖ ≤ ‖X‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    (fun t => (scale_norm hd _).trans (X.norm_coe_le_norm t))

lemma rescale_pureB (d : ℂ) (x : B) : rescale d (pureB x) = pureB x :=
  ContinuousMap.ext (fun _ => scale_zero d x)

lemma Turns.rescale {X T : Loop (V B)} (h : Turns X T) (d : ℂ) :
    Turns (rescale d X) (rescale d T) :=
  h.map _

end

private def firstPart : Loop (V B) →L[ℂ] Loop (V B) :=
  mapLoop ((ContinuousLinearMap.inl ℂ ℂ B).comp (ContinuousLinearMap.fst ℂ ℂ B))

private lemma rescale_eq (d : ℂ) (X : Loop (V B)) :
    rescale d X = d • firstPart X + rescale 0 X := by
  refine ContinuousMap.ext (fun t => Prod.ext ?_ ?_)
  · change d * (X t).1 = d * (X t).1 + 0 * (X t).1
    rw [zero_mul, add_zero]
  · change (X t).2 = d • (0 : B) + (X t).2
    rw [smul_zero, zero_add]

private lemma rescale_two (d : ℂ) (X : Loop (V B)) :
    rescale d (rescale 2 X) = rescale (d * 2) X :=
  ContinuousMap.ext (fun _ => Prod.ext (mul_assoc ..).symm rfl)

public lemma rescale_hol (z : ℂ × Loop (V B)) :
    AnalyticAt ℂ (fun q => rescale q.1 q.2) z := by
  have h : (fun q : ℂ × Loop (V B) => rescale q.1 q.2) =
      fun q => q.1 • firstPart q.2 + rescale 0 q.2 :=
    funext (fun _ => rescale_eq _ _)
  rw [h]
  exact (analyticAt_fst.smul (firstPart.analyticAt _ |>.comp analyticAt_snd)).add
    ((rescale 0).analyticAt _ |>.comp analyticAt_snd)

/-- Differentiating the scaled ansatz. -/
private lemma rescale_deriv {p : ℂ} {d : ℂ → ℂ} {d'} {Z : ℂ → Loop (V B)} {Z'}
    {n : ℂ → B} {n'}
    (hd : HasDerivAt d d' p) (hz : HasDerivAt Z Z' p) (hn : HasDerivAt n n' p) :
    HasDerivAt (fun q => rescale (d q) (pureB (n q) + d q • Z q))
      (rescale (d p) (pureB n' + (d' • rescale 2 (Z p) + d p • Z'))) p := by
  simp only [map_add, map_smul, rescale_pureB]
  apply HasDerivAt.add (pureB.hasFDerivAt.comp_hasDerivAt p hn)
  have a : HasDerivAt (fun q => rescale (d q) (Z q))
      (rescale (d p) Z' + d' • firstPart (Z p)) p := by
    have e : (fun q => rescale (d q) (Z q)) =
        fun q => d q • firstPart (Z q) + rescale 0 (Z q) :=
      funext (fun q => rescale_eq _ _)
    rw [e, rescale_eq (d p) Z', add_right_comm]
    exact (hd.smul (firstPart.hasFDerivAt.comp_hasDerivAt p hz)).add
      ((rescale 0).hasFDerivAt.comp_hasDerivAt p hz)
  refine (hd.smul a).congr_deriv ?_
  rw [rescale_two, rescale_eq (d p) (Z p), rescale_eq (d p * 2)]
  module

namespace Skew

variable (K : Skew (V B))

/-- The action constraint is

    avgA X = pair X T / 2,

where `T` is phase derivative of `X`. `Tangent` is the linearized constraint
on a variation `W` (the RHS linearizes formally to `pair W T` by parts;
see `tangent_of_constraint` for the calculation we need). -/
@[expose] public def Tangent (T W : Loop (V B)) : Prop :=
  avgA W = K.pair W T

public lemma Tangent.sub {K : Skew (V B)} {T W Z}
    (h : K.Tangent T W) (k : K.Tangent T Z) : K.Tangent T (W - Z) := by
  unfold Tangent at *
  rw [map_sub, map_sub, sub_apply, h, k]

private lemma constraint_secant {X Y T U : Loop (V B)}
    (hx : Turns X T) (hy : Turns Y U)
    (h : avgA X = K.pair X T / 2) (k : avgA Y = K.pair Y U / 2) :
    avgA (Y - X) = K.pair (Y - X) (T + U) / 2 := by
  rw [map_sub, k, h, map_sub, sub_apply, map_add, map_add]
  vector [K.parts hx hy]

/-- Differentiating the action constraint. We need not take a mixed derivative. -/
public lemma tangent_of_constraint {X T : ℂ → Loop (V B)} {p : ℂ} {W}
    (hx : HasDerivAt X W p) (ht : ContinuousAt T p)
    (hc : ∀ q, Turns (X q) (T q) ∧ avgA (X q) = K.pair (X q) (T q) / 2) :
    K.Tangent (T p) W := by
  rw [hasDerivAt_iff_tendsto_slope] at hx
  have ct : Continuous (fun z : Loop (V B) × Loop (V B) => K.pair z.1 z.2) :=
    (K.pair.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht' : Tendsto (fun q => T p + T q) (𝓝[≠] p) (𝓝 (T p + T p)) :=
    tendsto_const_nhds.add (ht.mono_left nhdsWithin_le_nhds)
  have h : Tendsto (fun q => K.pair (slope X p q) (T p + T q) / 2) _ _ :=
    ((ct.tendsto _).comp (hx.prodMk_nhds ht')).div_const 2
  rw [map_add, add_self_div_two] at h
  refine tendsto_nhds_unique ((avgA.continuous.tendsto W).comp hx)
    (h.congr (fun q => ?_))
  dsimp only [Function.comp_apply]
  rw [slope_def_module, K.pair.map_smul₂, map_smul,
    K.constraint_secant (hc p).1 (hc q).1 (hc p).2 (hc q).2,
    smul_eq_mul, smul_eq_mul, mul_div_assoc]

/-- Restore the constant action component. For the ansatz
`Y = pureB n + d • correct d g`, this enforces the action constraint
for `X = rescale d Y`. -/
private def correct (d : ℂ) (g : Loop (V B)) :=
  pureA (K.pair (rescale d (primitive g)) (rescale d (osc g)) / 2) + primitive g

private lemma turns_correct (d : ℂ) (g : Loop (V B)) :
    Turns (K.correct d g) (osc g) :=
  (turns_primitive g).const_add _

private lemma pair_zero {T : Loop (V B)} (ht : avg T = 0) (d a : ℂ) :
    K.pair (rescale d (pureA a)) T = 0 := by
  have h : rescale d (pureA (B := B) a) = pureLoop (d * a, 0) := rfl
  rw [h]
  exact K.pure_zero ht _

private lemma constraint_aux (d : ℂ) (g : Loop (V B)) :
    avgA (K.correct d g) = K.pair (rescale d (K.correct d g)) (rescale d (osc g)) / 2 := by
  let t := rescale d (osc g)
  have ht : avg t = 0 := ((turns_primitive g).rescale d).zero
  have h (a : ℂ) : K.pair (rescale d (pureA a)) (rescale d (osc g)) = 0 :=
    K.pair_zero ht d a
  have ha : avgA (primitive g) = 0 := congrArg Prod.fst (avg_primitive g)
  rw [correct, map_add, avgA_pureA, ha, add_zero, map_add, K.pair.map_add₂, h, zero_add]

private lemma constraint (d : ℂ) (g : Loop (V B)) (n : B) :
    let Y := pureB n + d • K.correct d g
    avgA (rescale d Y) = K.pair (rescale d Y) (rescale d (d • osc g)) / 2 := by
  have ht := ((turns_primitive g).rescale d).zero
  have h : K.pair (pureB n) (rescale d (osc g)) = 0 := K.pure_zero ht _
  dsimp only
  rw [avgA_rescale, map_add, avgA_pureB, zero_add, map_smul, K.constraint_aux,
    map_add, rescale_pureB, map_smul, map_smul, map_smul, K.pair.map_add₂, h, zero_add,
    K.pair.map_smul₂]
  simp only [smul_eq_mul, mul_div_assoc]

/-- In particular, a multiple of the phase derivative is tangent
(use `a=1`, `U` that derivative). -/
public lemma phase {U : Loop (V B)} (h : avg U = 0) (a b : ℂ) :
    K.Tangent (a • U) (b • U) := by
  have h' : avgA U = 0 := congrArg Prod.fst h
  rw [Tangent, map_smul, h', K.pair.map_smul₂, map_smul, K.alt, smul_zero,
    smul_zero, smul_zero]

/-- If `R` lies in the tangent kernel after scaling, controlling it modulo
a constant action loop is as good as controlling it entirely. -/
private lemma control {d : ℂ} (hd : d ≠ 0) (hle : ‖d‖ ≤ 1)
    {R Q T : Loop (V B)} {a : ℂ} (ht : avg T = 0) (ht' : ‖T‖ ≤ 1)
    (hr : K.Tangent (d • T) (rescale d R)) (hq : R = Q + pureA a) :
    ‖R‖ ≤ (2 + ‖K.pair‖) * ‖Q‖ := by
  rw [Tangent, avgA_rescale, map_smul, smul_eq_mul] at hr
  have ha := mul_left_cancel₀ hd hr
  rw [hq, map_add, avgA_pureA, map_add, K.pair.map_add₂, K.pair_zero ht d a,
    add_zero] at ha
  have b := K.pair.le_opNorm₂ (rescale d Q) T
  rw [← ha] at b
  have : ‖a‖ ≤ ‖Q‖ + ‖K.pair‖ * ‖Q‖ := by
    est [b, ht', rescale_le hle Q, avgA_le Q]
  rw [hq]
  est [pureA_le (B := B) a, this]

end Skew
end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

end

/-! # Construction of profiles -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Sector

open scoped CB OAI.MathematicalPhysics.NewtonianGravity.FastNormed

public abbrev Param (M : Type) := (ℂ × M) × ℂ

variable {M B : Type} [CB M] [CB B]

@[expose] public def den (u : Param M) := D u.1.1 u.2

/-! ## Nemytskii operator -/

namespace Model

variable (S : Model M B)

private lemma exists_run :
    ∃ g : Param M × Loop (V B) → Loop (V B), AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ t, g z t = S.G (z.1.1, z.1.2, z.2 t) t := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp S.hol_G.eventually_analyticAt
  let g (z : Param M × Loop (V B)) (t : Phase) := S.G (z.1.1, z.1.2, z.2 t) t
  have ha {z : Param M × Loop (V B)} (hz : z ∈ ball 0 r) (t) :
      AnalyticAt ℂ S.G (z.1.1, z.1.2, z.2 t) := by
    have b := mem_ball_zero_iff.mp hz
    rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff] at b
    exact h (mem_ball_zero_iff.mpr (max_lt b.1.1
      (max_lt b.1.2 ((z.2.norm_coe_le_norm t).trans_lt b.2))))
  have hc : ContinuousOn (Function.uncurry g) (ball 0 r ×ˢ univ) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    exact ((ha hp.1 p.2).continuousAt.comp_of_eq
      (continuousAt_fst.fst.fst.prodMk (continuousAt_fst.fst.snd.prodMk
        (continuousAt_fst.snd.eval continuousAt_snd))) rfl).eval continuousAt_snd
  have hd t : DifferentiableOn ℂ (fun z => g z t) (ball 0 r) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    let E := ContinuousMap.evalCLM ℂ (M := V B) t
    change DifferentiableAt ℂ (fun z => E (S.G (z.1.1, z.1.2, E z.2))) z
    cd [ha hz t]
    rfl
  obtain ⟨f, hf, he⟩ := AnalyticOnNhd.exists_curry isOpen_ball hc hd
  exact ⟨f, hf 0 (mem_ball_self hr), mem_of_superset (ball_mem_nhds _ hr) (fun z => he z)⟩

/-- `G` acting on a loop by evaluation at the loop phase (locally). -/
public def run : Param M × Loop (V B) → Loop (V B) := S.exists_run.choose

public lemma hol_run : AnalyticAt ℂ S.run 0 := S.exists_run.choose_spec.1

public lemma run_eq : ∀ᶠ z in 𝓝 0, ∀ t, S.run z t = S.G (z.1.1, z.1.2, z.2 t) t :=
  S.exists_run.choose_spec.2

end Model

public lemma hol_den (u : Param M) : AnalyticAt ℂ den u := by
  unfold den D
  cd

public lemma den_zero : den (0 : Param M) = 0 := by simp [den, D]

/-- Exact model after preliminary averaging. -/
public structure Exact (S : Model M B) where
  f : Param M × B → B
  H : Param M × B → Loop (V B)
  K : Skew (V B)
  hol_f : AnalyticAt ℂ f 0
  hol_H : AnalyticAt ℂ H 0
  trace_eq (u : Param M) (b : B) :
    S.G (u.1, u.2, 0, b) = pureB (f (u, b)) + den u ^ 4 • H (u, b)
  tangent : ∀ᶠ z : Param M × Loop (V B) × Loop (V B) in 𝓝 0,
    den z.1 ≠ 0 → Turns z.2.1 z.2.2 →
    K.Tangent (rescale (den z.1 ^ 4) z.2.2) (rescale (den z.1 ^ 4) (S.run (z.1, z.2.1)))

namespace Exact

variable {S : Model M B} (E : Exact S)

/-! ## Ansatz -/

private abbrev Y (B : Type) [CB B] := Loop (V B) × B

private def z (a : Param M × Y B) :=
  E.K.correct (den a.1 ^ 4) (S.k a.1.1 • a.2.1)

private def ansatz (a : Param M × Y B) :=
  pureB a.2.2 + den a.1 ^ 4 • E.z a

private def wiggle (S : Model M B) (a : Param M × Y B) :=
  osc (S.k a.1.1 • a.2.1)

private def angular (S : Model M B) (a : Param M × Y B) :=
  den a.1 ^ 4 • wiggle S a

private lemma turns (a) : Turns (E.ansatz a) (angular S a) :=
  ((E.K.turns_correct _ _).smul _).const_add _

private lemma hol_z : AnalyticAt ℂ E.z 0 := by
  unfold z Skew.correct
  cd [@hol_den, S.hol_k, @rescale_hol]
  rfl

private lemma hol_ansatz : AnalyticAt ℂ E.ansatz 0 := by
  unfold ansatz
  cd [@hol_den, E.hol_z]

private lemma hol_wiggle (S : Model M B) : AnalyticAt ℂ (wiggle S) 0 := by
  unfold wiggle
  cd [S.hol_k]
  rfl

private lemma hol_angular (S : Model M B) : AnalyticAt ℂ (angular S) 0 := by
  unfold angular
  cd [@hol_den, hol_wiggle S]

private lemma ansatz_zero : E.ansatz 0 = 0 := by simp [ansatz, den_zero]

private lemma angular_zero (S : Model M B) : angular S 0 = 0 := by
  simp [angular, den_zero]

private lemma wiggle_zero (S : Model M B) : wiggle S 0 = 0 := by simp [wiggle]

-- Avoid unfolding large operations in defeq checks.
attribute [local irreducible] z

private lemma to_zero {A C : Type} [CB A] [CB C] {f : A → C}
    (h : AnalyticAt ℂ f 0) (hz : f 0 = 0) : Tendsto f (𝓝 0) (𝓝 0) := by
  have ht := h.continuousAt.tendsto
  rw [hz] at ht
  exact ht

private lemma trace_run :
    ∀ᶠ a : Param M × Y B in 𝓝 0,
      S.run (a.1, pureB a.2.2) = pureB (E.f (a.1, a.2.2)) + den a.1 ^ 4 • E.H (a.1, a.2.2) := by
  have ht : Tendsto (fun a : Param M × Y B => (a.1, pureB a.2.2)) (𝓝 0) (𝓝 0) := by
    apply to_zero (by cd)
    simp
  filter_upwards [ht.eventually S.run_eq] with a ha
  rw [← E.trace_eq]
  exact ContinuousMap.ext ha

private def Remainder (J : Param M × Y B → Loop (V B)) (a : Param M × Y B) : Prop :=
  S.run (a.1, E.ansatz a) = pureB (E.f (a.1, a.2.2)) + den a.1 ^ 4 • J a

private lemma exists_J : ∃ J, AnalyticAt ℂ J 0 ∧ ∀ᶠ a in 𝓝 0, E.Remainder J a := by
  have hg : AnalyticAt ℂ
      (fun q : (Param M × Y B) × ℂ =>
        S.run (q.1.1, pureB q.1.2.2 + q.2 • E.z q.1)) 0 := by
    cd [S.hol_run, E.hol_z]
    all_goals simp
  obtain ⟨I, hol, hi⟩ := divide hg
  refine ⟨fun a => I (a, den a.1 ^ 4) + E.H (a.1, a.2.2), ?_, ?_⟩
  · cd [hol, @hol_den, E.hol_H]
    all_goals simp [den_zero]
  have hc : AnalyticAt ℂ (fun a : Param M × Y B => (a, den a.1 ^ 4)) 0 := by
    cd [@hol_den]
  have ht : Tendsto (fun a : Param M × Y B => (a, den a.1 ^ 4)) (𝓝 0) (𝓝 0) := by
    apply to_zero hc
    simp [den_zero]
  filter_upwards [ht.eventually hi, E.trace_run] with a ha tr
  rw [zero_smul, add_zero, tr] at ha
  unfold Remainder ansatz
  rw [smul_add, ha]
  abel

private def J := E.exists_J.choose

private lemma hol_J : AnalyticAt ℂ E.J 0 := E.exists_J.choose_spec.1

/-! ## Equations -/

private def transport (a : Param M × Y B) (v : Y B) :=
  (4 * a.1.2 * den a.1) • rescale 2 (E.z a) +
    fderiv ℂ E.z a ((0, den a.1 ^ 2), v)

private def ck : CK M (Loop (V B)) B where
  Φ q := E.transport (q.2.1, q.1) q.2.2 - den q.2.1 ^ 2 • E.J (q.2.1, q.1)
  Ψ a := E.f (a.1, a.2.2) - den a.1 ^ 2 • (avg a.2.1).2
  holΦ := by
    unfold transport
    cd [@hol_den, E.hol_z, E.hol_J]
    all_goals rfl
  holΨ := by
    cd [@hol_den, E.hol_f]
    rfl
  nil := Eventually.of_forall fun _ => by
    simp [transport, den_zero]
    exact map_zero (fderiv ℂ _ _)

/-- The scaled-back p-derivative. -/
private def W (a : Param M × Y B) (dy : Y B) :=
  pureB dy.2 + den a.1 ^ 2 • E.transport a (den a.1 ^ 2 • dy)

/-- The scaled-back derivative including phase motion. -/
private def along (a : Param M × Y B) (dy : Y B) :=
  E.W a dy - den a.1 ^ 2 • osc a.2.1

/-- Defect modulo a constant in the action direction. -/
private lemma residual {a : Param M × Y B} (hr : E.Remainder E.J a) (dy : Y B) :
    E.along a dy - S.run (a.1, E.ansatz a) =
      den a.1 ^ 2 • (E.ck.Φ (a.2, a.1, den a.1 ^ 2 • dy) - a.2.1) +
      pureB (dy.2 - E.ck.Ψ a) +
      pureA (den a.1 ^ 2 • (avg a.2.1).1) := by
  rcases a with ⟨u, y⟩
  unfold Remainder at hr
  rw [hr, along, W, osc_def, pure_split]
  simp only [ck, map_sub, map_smul]
  module

attribute [local irreducible] W along ck

/-! ## Conditions in a neighborhood -/

private structure Good (a : Param M × Y B) : Prop where
  small : ‖den a.1‖ ≤ 1
  small_wiggle : ‖wiggle S a‖ ≤ 1
  hol_z : AnalyticAt ℂ E.z a
  hol_ansatz : AnalyticAt ℂ E.ansatz a
  hol_angular : AnalyticAt ℂ (angular S) a
  remainder : E.Remainder E.J a
  eval (t : Phase) : S.run (a.1, E.ansatz a) t = S.G (a.1.1, a.1.2, E.ansatz a t) t
  tangent : den a.1 ≠ 0 →
    E.K.Tangent (rescale (den a.1 ^ 4) (angular S a))
      (rescale (den a.1 ^ 4) (S.run (a.1, E.ansatz a)))

private lemma good : ∀ᶠ a in 𝓝 0, E.Good a := by
  have ha := to_zero E.hol_ansatz E.ansatz_zero
  have ht := to_zero (hol_angular S) (angular_zero S)
  have hp : Tendsto (fun a : Param M × Y B => a.1) (𝓝 0) (𝓝 0) :=
    continuous_fst.tendsto _
  have ev := (hp.prodMk_nhds ha).eventually S.run_eq
  have tv := (hp.prodMk_nhds (ha.prodMk_nhds ht)).eventually E.tangent
  have sd := ((to_zero (hol_den _) den_zero).comp hp).eventually
    (closedBall_mem_nhds _ zero_lt_one)
  have sw := (to_zero (hol_wiggle S) (wiggle_zero S)).eventually
    (closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [sd, sw, E.hol_z.eventually_analyticAt,
    E.hol_ansatz.eventually_analyticAt, (hol_angular S).eventually_analyticAt,
    E.exists_J.choose_spec.2, ev, tv] with a hd hw hz ha ht hr he hv
  exact ⟨mem_closedBall_zero_iff.mp hd, mem_closedBall_zero_iff.mp hw,
    hz, ha, ht, hr, he, fun h => hv h (E.turns a)⟩

/-! ## Derivative and defect -/

private def X (a : Param M × Y B) :=
  rescale (den a.1 ^ 4) (E.ansatz a)

private def T (S : Model M B) (a : Param M × Y B) :=
  rescale (den a.1 ^ 4) (angular S a)

private lemma turnsX (a) : Turns (E.X a) (T S a) := (E.turns a).rescale _

private lemma cost (a) : avgA (E.X a) = E.K.pair (E.X a) (T S a) / 2 := by
  unfold X ansatz z T angular wiggle
  exact E.K.constraint _ _ _

namespace Good

variable {E} {x : ℂ × M} {y : ℂ → Y B} {dy : Y B} {p : ℂ}

private lemma deriv (h : E.Good ((x, p), y p)) (hy : HasDerivAt y dy p) :
    HasDerivAt (fun q => E.X ((x, q), y q))
      (rescale (den (x, p) ^ 4) (E.W ((x, p), y p) dy)) p := by
  have hd : HasDerivAt (fun q => den (x, q) ^ 4) (4 * p * den (x, p) ^ 3) p := by
    have he : HasDerivAt (fun q => den (x, q)) p p := by
      unfold den D
      cd
      ring
    refine (he.pow 4).congr_deriv ?_
    ring
  have hz := h.hol_z.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun q => ((x, q), y q)) p
    (((hasDerivAt_const p x).prodMk (hasDerivAt_id' p)).prodMk hy)
  refine (rescale_deriv hd hz (snd_deriv hy)).congr_deriv ?_
  unfold W transport
  dsimp only [Function.comp_apply]
  have hp (r : ℂ) : (((0 : ℂ × M), r), r • dy) = r • (((0 : ℂ × M), 1), dy) :=
    Prod.ext (Prod.ext (smul_zero _).symm (mul_one _).symm) rfl
  rw [hp, map_smul]
  apply congrArg
  module

private lemma tangent_W (h : E.Good ((x, p), y p)) (hy : HasDerivAt y dy p) :
    E.K.Tangent (T S ((x, p), y p)) (rescale (den (x, p) ^ 4) (E.W ((x, p), y p) dy)) := by
  refine E.K.tangent_of_constraint (T := fun q => T S ((x, q), y q)) (h.deriv hy)
    ?_ (fun _ => ⟨E.turnsX _, E.cost _⟩)
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  unfold T
  cd [@rescale_hol, @hol_den, h.hol_angular, hy]

end Good

private lemma tangent_along {a : Param M × Y B} {dy}
    (hw : E.K.Tangent (T S a) (rescale (den a.1 ^ 4) (E.W a dy))) :
    E.K.Tangent (T S a) (rescale (den a.1 ^ 4) (E.along a dy)) := by
  rw [along, map_sub]
  refine hw.sub ?_
  rw [T, angular, wiggle, map_smul, map_smul, map_smul, map_smul, smul_smul]
  refine E.K.phase ?_ _ _
  rw [avg_rescale, avg_osc, map_zero]

private def C : ℝ := (2 + ‖E.K.pair‖) * 2

private lemma defect {a : Param M × Y B} {dy} {ε : ℝ}
    (h : E.Good a) (hd : den a.1 ≠ 0)
    (hw : E.K.Tangent (T S a) (rescale (den a.1 ^ 4) (E.W a dy)))
    (ha : E.ck.Approx a.1 a.2 dy ε) :
    dist (E.along a dy) (S.run (a.1, E.ansatz a)) ≤ E.C * ε := by
  have htan : E.K.Tangent (den a.1 ^ 4 • rescale (den a.1 ^ 4) (wiggle S a))
      (rescale (den a.1 ^ 4) (E.along a dy - S.run (a.1, E.ansatz a))) := by
    rw [← map_smul, map_sub]
    exact (E.tangent_along hw).sub (h.tangent hd)
  have hs (n : ℕ) : ‖den a.1 ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h.small
  rw [dist_eq_norm]
  have ht : avg (rescale (den a.1 ^ 4) (wiggle S a)) = 0 := by
    rw [avg_rescale, wiggle, avg_osc, map_zero]
  refine (E.K.control (pow_ne_zero 4 hd) (hs 4) ht
    ((rescale_le (hs 4) _).trans h.small_wiggle) htan (E.residual h.remainder dy)).trans ?_
  rw [C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans ?_) (by positivity)
  rw [norm_smul, ← dist_eq_norm, two_mul]
  exact add_le_add ((mul_le_of_le_one_left dist_nonneg (hs 2)).trans ha.1)
    ((pureB_le _).trans (by rw [← dist_eq_norm]; exact ha.2))

/-! ## Assembly -/

private lemma velocity (a : Param M × Y B) (dy : Y B) :
    let v := vel (S.k a.1.1) a.1.1.1 a.1.2
    v • rescale (den a.1 ^ 4) (E.W a dy) + T S a =
      rescale (den a.1 ^ 4) (v • E.along a dy) := by
  dsimp only
  rw [← map_smul, T, ← map_add]
  apply congrArg
  rw [angular, wiggle, map_smul, vel, along, den]
  module

private def solution (f : CK.Family M (Loop (V B)) B) (q) :=
  E.ansatz ((q.1.1, q.2), f q)

private lemma profile (f : CK.Family M (Loop (V B)) B)
    (x : ℂ × M) (b : B) {ρ ε ε' η : ℝ} (herr : E.C * ε ≤ ε')
    (root : (f ((x, b), x.1)).2 = b)
    (ok : ∀ p, ‖p‖ < 8 * ρ →
      AnalyticAt ℂ f ((x, b), p) ∧
      E.Good ((x, p), f ((x, b), p)) ∧ ‖E.solution f ((x, b), p)‖ ≤ η ∧
      ∃ dy, HasDerivAt (fun q => f ((x, b), q)) dy p ∧
        E.ck.Approx (x, p) (f ((x, b), p)) dy ε) :
    S.Profile x b ρ ε' η (E.solution f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hf, h, hb, -⟩ := ok p hp
    refine ⟨?_, hb⟩
    unfold solution
    cd [hf, h.hol_ansatz]
  · intro t
    simp only [solution, ansatz, den, D, sub_self, zero_div,
      zero_pow (by decide : 4 ≠ 0), zero_smul, add_zero, root]
    rfl
  · intro p ψ t hp hd v y hv
    obtain ⟨_, h, _, dy, hy, ha⟩ := ok _ hp
    let a := ((x, p t), f ((x, b), p t))
    let θ : Phase := ((t + ψ : ℝ) : Phase)
    refine ⟨E.along a dy θ, ?_, ?_⟩
    · have diag := diagonal ((h.deriv (y := fun q => f ((x, b), q)) hy).scomp
        (h := p) t hv) (E.turnsX a) ψ
      have eq : v • rescale (den (x, p t) ^ 4) (E.W a dy) + T S a =
          rescale (den (x, p t) ^ 4) (v • E.along a dy) :=
        E.velocity a dy
      rw [eq] at diag
      exact diag
    · have tan := h.tangent_W (y := fun q => f ((x, b), q)) hy
      have est := (E.defect (dy := dy) h hd tan ha).trans herr
      have eq : S.run (a.1, E.ansatz a) θ = S.G (x, p t, y t) θ := h.eval θ
      rw [← eq]
      exact (ContinuousMap.dist_apply_le_dist θ).trans est

include E

/-- Exponentially accurate disk profiles. -/
public theorem disk : S.Disk := by
  intro η hη
  have hsmall : ∀ᶠ a in 𝓝 0, ‖E.ansatz a‖ ≤ η :=
    (to_zero E.hol_ansatz E.ansatz_zero).eventually
      (mem_of_superset (closedBall_mem_nhds 0 hη) (fun _ => mem_closedBall_zero_iff.mp))
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp (E.good.and hsmall)
  obtain ⟨d, hd, r, hr, ev⟩ := E.ck.solve s hs
  refine ⟨d / 2, half_pos hd, min s r, lt_min hs hr, ?_⟩
  filter_upwards [ev, Ioc_mem_nhdsGT (show 0 < s / 8 by positivity),
    Watson.decay.absorb (m := 3) (by decide) (half_lt_self hd) E.C]
      with ρ ⟨f, hf⟩ ⟨_, hρ⟩ herr
  refine ⟨E.solution f, fun x b hw hm hb => ?_⟩
  obtain ⟨root, ok⟩ := hf x b hw (lt_min_iff.mp hm).2 (lt_min_iff.mp hb).2
  refine E.profile f x b herr root (fun p hp => ?_)
  obtain ⟨hol, bound, approx⟩ := ok p hp
  have hu : ‖(x, p)‖ ≤ s := max_le
    (max_le (by est [hw, hρ]) (lt_min_iff.mp hm).1.le)
    (by est [hp, hρ])
  obtain ⟨ha, hsmall⟩ := hs' (a := ((x, p), f ((x, b), p)))
    (mem_closedBall_zero_iff.mpr (max_le hu bound))
  exact ⟨hol, ha, hsmall, approx⟩

end Exact
end OAI.MathematicalPhysics.NewtonianGravity.Two.Sector
