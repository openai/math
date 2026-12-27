module

public import OAI.AlgebraicGeometry.EllipticCurve.Singular.TangentDirections
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import OAI.AlgebraicGeometry.EllipticCurve.Singular.PointCount
import OAI.AlgebraicGeometry.EllipticCurve.VariableChange.Affine
import OAI.AlgebraicGeometry.EllipticCurve.AffinePoint.BaseChange

/-!
# Euler parameters of a Weierstrass equation over a finite field

For a field of size $q$, write $N$ for the number of smooth points,
including infinity. If the cubic is smooth its parameters are
$(q+1-N,q)$. If the cubic is singular they are $(q-N,0)$. These
numbers are unchanged by a Weierstrass coordinate change or an
isomorphism of the field.
-/

namespace OAI.ArithmeticGeometry.WeierstrassCurve

@[expose] public noncomputable section

open _root_.WeierstrassCurve OAI.AlgebraicGeometry.EllipticCurve.Singular
open scoped Classical

variable {k : Type*} [Field k] (W : WeierstrassCurve k)

/-- The pair $(a,b)$ giving the polynomial $1-aX+bX^2$. -/
def reductionParameters : ℤ × ℤ :=
  if W.Δ ≠ 0 then
    ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point, Nat.card k)
  else if W.c₄ ≠ 0 then
    ((if (tangentPolynomial W).Splits then 1 else -1), 0)
  else (0, 0)

@[simp] theorem reductionParameters_smul (c : VariableChange k) :
    reductionParameters (c • W) = reductionParameters W := by
  simp [reductionParameters, variableChange_Δ, variableChange_c₄]

@[simp] theorem reductionParameters_map_equiv {k' : Type*} [Field k'] (i : k ≃+* k') :
    reductionParameters (W.map (i : k →+* k')) = reductionParameters W := by
  have hc : Nat.card (W.map (i : k →+* k')).toAffine.Point = Nat.card W.toAffine.Point :=
    Nat.card_congr
      (AlgebraicGeometry.EllipticCurve.AffinePoint.mapRingEquiv W.toAffine i).symm.toEquiv
  unfold reductionParameters
  rw [hc, Nat.card_congr i.toEquiv]
  simp

theorem reductionParameters_of_discriminant_eq_zero [Finite k] (hd : W.Δ = 0) :
    reductionParameters W = ((Nat.card k : ℤ) - Nat.card W.toAffine.Point, 0) := by
  rw [reductionParameters, ite_eq_right (not_not.mpr hd)]
  by_cases hc : W.c₄ = 0
  · rw [ite_eq_right (not_not.mpr hc), card_point_of_cusp hd hc, sub_self]
  · rw [ite_eq_left hc, card_point_of_node hd hc, Prod.mk.injEq]
    have : 0 < Nat.card k := Nat.card_pos
    split_ifs <;> omega

end

end OAI.ArithmeticGeometry.WeierstrassCurve
