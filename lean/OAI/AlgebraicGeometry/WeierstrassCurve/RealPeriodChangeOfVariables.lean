module

public import OAI.AlgebraicGeometry.WeierstrassCurve.RealPeriodIntegral
import OAI.AlgebraicGeometry.WeierstrassCurve.RealDifferentialDensity
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# How the real period scales with a change of Weierstrass equation

A change with multiplier `u` multiplies the integral by `|u|`.
-/

public noncomputable section

namespace OAI.AlgebraicGeometry.WeierstrassCurve

open OAI.AlgebraicGeometry _root_.WeierstrassCurve

open MeasureTheory

theorem omegaIntegral_variableChange (W : WeierstrassCurve ℝ) (C : VariableChange ℝ) :
    omegaIntegral (C • W) = |(C.u : ℝ)| * omegaIntegral W := by
  have hu := C.u.ne_zero
  let f (x : ℝ) := (C.u : ℝ) ^ 2 * x + C.r
  have hf (x) : HasDerivWithinAt f ((C.u : ℝ) ^ 2) Set.univ x := by
    simpa only [mul_one] using
      (((hasDerivAt_id' x).const_mul ((C.u : ℝ) ^ 2)).add_const C.r).hasDerivWithinAt
        (s := Set.univ)
  have hi : Function.Injective f :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel h)
  have hs : Function.Surjective f := by
    intro x
    refine ⟨(x - C.r) / (C.u : ℝ) ^ 2, ?_⟩
    dsimp only [f]
    field_simp
    ring
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => hf x) hi.injOn (omegaDensity W)
  rw [Set.image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at e
  unfold omegaIntegral
  rw [e, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have ec : W.twoTorsionPolynomial.toPoly.eval (f x) = ((C.u : ℝ) ^ 3) ^ 2 *
      (C • W).twoTorsionPolynomial.toPoly.eval x := by
    simp only [eval_toPoly_twoTorsionPolynomial, f, variableChange_b₂, variableChange_b₄,
      variableChange_b₆, Units.val_inv_eq_inv_val]
    field_simp
    ring
  dsimp only
  rw [omegaDensity_eq, omegaDensity_eq, ec, smul_eq_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_pow, abs_pow, mul_inv]
  field_simp

theorem omegaIntegral_baseChange_variableChange (E : WeierstrassCurve ℚ) (C : VariableChange ℚ) :
    omegaIntegral ((C • E).baseChange ℝ) =
    |((C.u : ℚ) : ℝ)| * omegaIntegral (E.baseChange ℝ) := by
  rw [baseChange, ← map_variableChange, omegaIntegral_variableChange]
  simp [VariableChange.map, baseChange]

end OAI.AlgebraicGeometry.WeierstrassCurve

end
