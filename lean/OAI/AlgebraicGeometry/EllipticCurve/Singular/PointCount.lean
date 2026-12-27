module

public import OAI.AlgebraicGeometry.EllipticCurve.Singular.NormalForm
public import OAI.AlgebraicGeometry.EllipticCurve.Singular.TangentDirections
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import OAI.AlgebraicGeometry.EllipticCurve.VariableChange.Affine
import OAI.Algebra.QuadraticDiscriminant

/-!
# Counting the smooth points of a singular Weierstrass cubic

Projection from the singular point sends $(x,y)$ to the slope $y/x$.
Each slope other than the tangent slopes gives one point. Including
infinity, the count over a finite field of order $q$ is $q$ for a cusp,
$q-1$ for a split node and $q+1$ for a nonsplit node.
-/

open WeierstrassCurve Affine
open scoped Classical

namespace OAI.AlgebraicGeometry.EllipticCurve.Singular

@[expose] public noncomputable section

variable {k : Type*} [Field k] {W : WeierstrassCurve k}

/-- The $x$-coordinate of the third intersection with the line $y=mx$. -/
def xOfSlope (W : WeierstrassCurve k) (m : k) : k :=
  m ^ 2 + W.a₁ * m - W.a₂

namespace IsSingularAtOrigin

theorem x_ne_zero (hc : IsSingularAtOrigin W) {x y : k}
    (h : W.toAffine.Nonsingular x y) : x ≠ 0 := by
  rw [Affine.nonsingular_iff, Affine.equation_iff, hc.a₃_eq_zero, hc.a₄_eq_zero, hc.a₆_eq_zero] at h
  grind

theorem xOfSlope_div (hc : IsSingularAtOrigin W) {x y : k}
    (h : W.toAffine.Nonsingular x y) : xOfSlope W (y / x) = x := by
  have hx := x_ne_zero hc h
  have he := h.1
  rw [Affine.equation_iff, hc.a₃_eq_zero, hc.a₄_eq_zero, hc.a₆_eq_zero] at he
  rw [xOfSlope]
  field_simp
  linear_combination he

theorem nonsingular_of_xOfSlope_ne_zero (hc : IsSingularAtOrigin W) {m : k}
    (hm : xOfSlope W m ≠ 0) :
    W.toAffine.Nonsingular (xOfSlope W m) (m * xOfSlope W m) := by
  rw [Affine.nonsingular_iff, Affine.equation_iff, hc.a₃_eq_zero, hc.a₄_eq_zero, hc.a₆_eq_zero]
  unfold xOfSlope at *
  constructor
  · ring
  by_contra! hs
  apply pow_ne_zero 2 hm
  linear_combination -hs.1 - m * hs.2

/-- Projection from the origin, with the tangent directions excluded. -/
def nonsingularPointEquivSlope (hc : IsSingularAtOrigin W) :
    { xy : k × k // W.toAffine.Nonsingular xy.1 xy.2 } ≃ { m // xOfSlope W m ≠ 0 } where
  toFun
    | ⟨(x, y), h⟩ => ⟨y / x, by rw [xOfSlope_div hc h]; exact x_ne_zero hc h⟩
  invFun m := ⟨(xOfSlope W m, m.val * xOfSlope W m), nonsingular_of_xOfSlope_ne_zero hc m.property⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    apply Subtype.ext
    change (xOfSlope W (y / x), y / x * xOfSlope W (y / x)) = (x, y)
    rw [xOfSlope_div hc h, div_mul_cancel₀ _ (x_ne_zero hc h)]
  right_inv m := Subtype.ext (mul_div_cancel_right₀ _ m.property)

theorem card_point_add_card_excluded_slopes [Finite k] (hc : IsSingularAtOrigin W) :
    Nat.card W.toAffine.Point + Nat.card { m // xOfSlope W m = 0 } = Nat.card k + 1 := by
  classical
  rw [Nat.card_congr (nonsingularPointEquiv _)]
  change Nat.card (Option _) + _ = _
  rw [Nat.card_congr (Equiv.optionCongr (nonsingularPointEquivSlope hc)),
    ← Nat.card_congr (Equiv.sumCompl (fun m => xOfSlope W m = 0)), Nat.card_sum]
  let := Fintype.ofFinite k
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, ne_eq]
  omega

theorem c₄_eq_discrim_sq (h : IsSingularAtOrigin W) :
    W.c₄ = (discrim 1 W.a₁ (-W.a₂)) ^ 2 := by
  simp [discrim, c₄, b₂, b₄, h.a₃_eq_zero, h.a₄_eq_zero]

theorem eval_tangentPolynomial (h : IsSingularAtOrigin W) (m : k) :
    (tangentPolynomial W).eval m = W.c₄ * xOfSlope W m := by
  simp [tangentPolynomial, xOfSlope, b₆, b₄, h.a₃_eq_zero, h.a₄_eq_zero, h.a₆_eq_zero]
  ring

theorem splits_tangentPolynomial_iff_exists (h : IsSingularAtOrigin W) (hc : W.c₄ ≠ 0) :
    (tangentPolynomial W).Splits ↔ ∃ m, xOfSlope W m = 0 := by
  simp only [splits_tangentPolynomial_iff _ hc, h.eval_tangentPolynomial, mul_eq_zero, hc, false_or]

variable [Finite k]

theorem card_point_of_cusp (h : IsSingularAtOrigin W) (hc : W.c₄ = 0) :
    Nat.card W.toAffine.Point = Nat.card k := by
  have hd := sq_eq_zero_iff.mp (h.c₄_eq_discrim_sq.symm.trans hc)
  have hq : Nat.card { m // xOfSlope W m = 0 } = 1 := by
    simpa only [xOfSlope, sq, one_mul, sub_eq_add_neg] using
      OAI.Algebra.QuadraticDiscriminant.card_roots_of_discrim_eq_zero one_ne_zero hd
  have := h.card_point_add_card_excluded_slopes
  omega

theorem card_point_of_node (h : IsSingularAtOrigin W) (hc : W.c₄ ≠ 0) :
    Nat.card W.toAffine.Point =
      if ∃ m, xOfSlope W m = 0 then Nat.card k - 1 else Nat.card k + 1 := by
  have hd : discrim 1 W.a₁ (-W.a₂) ≠ 0 := by simpa [h.c₄_eq_discrim_sq] using hc
  have hq : Nat.card { m // xOfSlope W m = 0 } = if ∃ m, xOfSlope W m = 0 then 2 else 0 := by
    simpa only [xOfSlope, sq, one_mul, sub_eq_add_neg] using
      OAI.Algebra.QuadraticDiscriminant.card_roots_of_discrim_ne_zero one_ne_zero hd
  have := h.card_point_add_card_excluded_slopes
  split_ifs at hq ⊢ <;> omega

end IsSingularAtOrigin

variable [Finite k]

theorem card_point_of_cusp (hd : W.Δ = 0) (hc : W.c₄ = 0) :
    Nat.card W.toAffine.Point = Nat.card k := by
  obtain ⟨c, h⟩ := exists_variableChange_of_discriminant_eq_zero W hd
  simpa using h.card_point_of_cusp (by rw [variableChange_c₄, hc, mul_zero])

theorem card_point_of_node (hd : W.Δ = 0) (hc : W.c₄ ≠ 0) :
    Nat.card W.toAffine.Point =
      if (tangentPolynomial W).Splits then Nat.card k - 1 else Nat.card k + 1 := by
  obtain ⟨c, h⟩ := exists_variableChange_of_discriminant_eq_zero W hd
  have hc' : (c • W).c₄ ≠ 0 := by simpa [variableChange_c₄] using hc
  have e := h.card_point_of_node hc'
  simpa [← h.splits_tangentPolynomial_iff_exists hc'] using e

end

end OAI.AlgebraicGeometry.EllipticCurve.Singular
