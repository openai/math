module

public import OAI.AlgebraicGeometry.WeierstrassCurve.RealPeriodIntegral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# The real density and the two-torsion polynomial

Above an x coordinate with positive two-torsion polynomial, each of the two
points contributes the reciprocal square root of that polynomial.
-/

public noncomputable section

namespace OAI.AlgebraicGeometry.WeierstrassCurve

open OAI.AlgebraicGeometry _root_.WeierstrassCurve

variable {W : WeierstrassCurve ℝ}

/-- Complete the square over the reals. -/
theorem equation_iff_sq {x y : ℝ} :
    W.toAffine.Equation x y ↔ W.omegaDenom x y ^ 2 = W.twoTorsionPolynomial.toPoly.eval x :=
  W.equation_iff_sq_of_isRegular x y (.of_ne_zero (by norm_num))

theorem finite_realFiber (W : WeierstrassCurve ℝ) (x : ℝ) : Finite (RealFiber W x) := by
  rw [show RealFiber W x = ↑({y | W.toAffine.Equation x y} : Set ℝ) from rfl]
  apply Set.finite_coe_iff.mpr
  rcases Set.eq_empty_or_nonempty {y | W.toAffine.Equation x y} with h | ⟨y, hy⟩
  · rw [h]
    exact Set.finite_empty
  apply (Set.toFinite ({y, W.toAffine.negY x y} : Set ℝ)).subset
  intro z hz
  exact Affine.Y_eq_of_X_eq hz hy rfl

theorem omegaDensity_of_equation {x y : ℝ} (h : W.toAffine.Equation x y)
    (hne : omegaDenom W x y ≠ 0) : omegaDensity W x = 2 * |omegaDenom W x y|⁻¹ := by
  let a : RealFiber W x := ⟨y, h⟩
  let b : RealFiber W x := ⟨W.toAffine.negY x y, (Affine.equation_neg ..).mpr h⟩
  have hneg : omegaDenom W x b.val = -omegaDenom W x y := by
    simp only [b, Affine.negY, omegaDenom, toAffine]
    ring
  have hab : a ≠ b := fun e => hne <| by
    rw [← e] at hneg
    dsimp only [a] at hneg
    linarith
  unfold omegaDensity
  rw [tsum_eq_sum (s := {a, b})]
  · rw [Finset.sum_pair hab, hneg, abs_neg, two_mul]
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    exact (hz ((Affine.Y_eq_of_X_eq z.property h rfl).imp Subtype.ext Subtype.ext)).elim

theorem omegaDensity_eq_zero {x : ℝ}
    (h : ∀ y, W.toAffine.Equation x y → omegaDenom W x y = 0) :
    omegaDensity W x = 0 := by
  unfold omegaDensity
  simp [h _ (Subtype.property _)]

theorem omegaDensity_eq (x : ℝ) :
    omegaDensity W x = 2 * (W.twoTorsionPolynomial.toPoly.eval x).sqrt⁻¹ := by
  rcases le_or_gt (W.twoTorsionPolynomial.toPoly.eval x) 0 with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos h, inv_zero, mul_zero]
    exact omegaDensity_eq_zero fun y hy => by nlinarith [equation_iff_sq.mp hy]
  let y := ((W.twoTorsionPolynomial.toPoly.eval x).sqrt - W.a₁ * x - W.a₃) / 2
  have hy : omegaDenom W x y = (W.twoTorsionPolynomial.toPoly.eval x).sqrt := by
    unfold y omegaDenom
    ring
  rw [omegaDensity_of_equation (y := y), hy, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [equation_iff_sq, hy, Real.sq_sqrt h.le]
  · rw [hy]
    positivity

theorem finite_vertical_tangencies (W : WeierstrassCurve ℝ) :
    {P : ℝ × ℝ | W.toAffine.Equation P.1 P.2 ∧ omegaDenom W P.1 P.2 = 0}.Finite := by
  have hn : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro e
    have := congrArg Cubic.a ((Cubic.toPoly_eq_zero_iff _).mp e)
    change (4 : ℝ) = 0 at this
    norm_num at this
  let f (x : ℝ) := (x, -(W.a₁ * x + W.a₃) / 2)
  refine ((Polynomial.finite_setOfPred_isRoot hn).image f).subset ?_
  rintro ⟨x, y⟩ ⟨(h : W.toAffine.Equation x y), (e : omegaDenom W x y = 0)⟩
  refine ⟨x, ?_, Prod.ext rfl ?_⟩
  · change Polynomial.eval x W.twoTorsionPolynomial.toPoly = 0
    rw [← equation_iff_sq.mp h, e, zero_pow two_ne_zero]
  · unfold omegaDenom at e
    dsimp only [f]
    linarith

end OAI.AlgebraicGeometry.WeierstrassCurve

end
