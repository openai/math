module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Cylinder
import OAI.NumberTheory.Langlands.Sb.SbTensorLimit
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift

/-!
# Tensor formula for the cost of a rectangle
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

variable {R : Arith} {A B : R.Bundle}

@[simp] theorem rational_bundle (x : A.Panel) (X : A.Cut) :
    x.bundle.Rational X ↔ A.Rational X :=
  (x.bundle.rational_form X).symm.trans
    ((Form.rational_iff_of_le x.form_le X).trans (A.rational_form X))

variable [IsDense R] [FormComplete R]

omit [FormComplete R] in
theorem Bound.d_bundle {x : A.Panel} (hx : x.Bound) (X : A.Cut) :
    x.bundle.d X = A.d X - ↑(x.cost X) := (x.bundle.d_form X).symm.trans (hx.d X)

theorem top_cost (X : A.Cut) : (⊤ : A.Panel).cost X = 0 := by
  rw [bound_top.cost_eq le_rfl]
  exact gap_eq_zero.mpr le_top

namespace Bound

variable {x : A.Panel} {y : B.Panel} (hx : x.Bound) (hy : y.Bound)
include hx hy

omit [FormComplete R] in
private theorem cost_rat {X : A.Cut} {Y : B.Cut} (hX : A.Rational X) (hY : B.Rational Y) :
    (x.tensor y).cost (X.tensor Y) = x.cost X * rk Y + y.cost Y * rk X := by
  have h := (hx.tensor hy).d (X.tensor Y)
  rw [form_tensor, form, form, tensor_form, d_form,
    d_tensor ((rational_bundle _ _).mpr hX) ((rational_bundle _ _).mpr hY),
    hx.d_bundle, hy.d_bundle, d_tensor hX hY, hX.d_eq, hY.d_eq] at h
  simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  change _ = _ * R.rank Y.obj + _ * R.rank X.obj
  linarith only [h]

theorem cost_tensor (X : A.Cut) (Y : B.Cut) :
    (x.tensor y).cost (X.tensor Y) = x.cost X * rk Y + y.cost Y * rk X := by
  refine A.dense.denseRange_val.induction_on X ?_ ?_
  · exact isClosed_eq
      ((hx.tensor hy).continuous_cost.comp (Sb.scalesGap_tensor_right Y).continuous)
      ((hx.continuous_cost.mul continuous_const).add (continuous_const.mul continuous_rk))
  · intro i
    refine B.dense.denseRange_val.induction_on Y ?_ ?_
    · exact isClosed_eq
        ((hx.tensor hy).continuous_cost.comp (Sb.scalesGap_tensor_left i.1).continuous)
        ((continuous_const.mul continuous_rk).add (hy.continuous_cost.mul continuous_const))
    · intro j
      exact cost_rat hx hy i.2 j.2

end Bound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
