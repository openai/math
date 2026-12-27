module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

/-!
# Completing the square in a Weierstrass equation

The cubic obtained by completing the square is the two-torsion polynomial.
When four is a non-zero-divisor, vanishing of the affine polynomial is
equivalent to this completed-square equation.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.WeierstrassCurve

open OAI.AlgebraicGeometry _root_.WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R)

/-- Denominator of the invariant differential in affine coordinates. -/
def omegaDenom : R := 2 * y + W.a₁ * x + W.a₃

theorem evalEval_polynomialY_eq_omegaDenom :
    W.toAffine.polynomialY.evalEval x y = W.omegaDenom x y := by
  simp [Affine.evalEval_polynomialY, omegaDenom, toAffine]

theorem four_mul_evalEval :
    4 * W.toAffine.polynomial.evalEval x y =
      W.omegaDenom x y ^ 2 - W.twoTorsionPolynomial.toPoly.eval x := by
  simp only [Affine.evalEval_polynomial, eval_toPoly_twoTorsionPolynomial,
    toAffine, omegaDenom, b₂, b₄, b₆]
  ring

theorem equation_iff_sq_of_isRegular (h : IsRegular (4 : R)) :
    W.toAffine.Equation x y ↔ W.omegaDenom x y ^ 2 = W.twoTorsionPolynomial.toPoly.eval x := by
  rw [Affine.Equation, ← h.left.mul_left_eq_zero_iff, four_mul_evalEval, sub_eq_zero]

end OAI.AlgebraicGeometry.WeierstrassCurve

end
