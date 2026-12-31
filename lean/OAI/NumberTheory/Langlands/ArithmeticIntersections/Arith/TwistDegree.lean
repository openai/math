module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.TensorSbBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Degree change under twist
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}


namespace Twist

@[simp] theorem deg_add (D E : R.Twist) : (D + E).deg = D.deg + E.deg := by
  change Form.deg (D.form +ᵥ E.form) = _
  rw [Form.vadd_def, Form.deg_reframe, Form.deg_tensor, R.rank_unit, one_mul, mul_one, add_comm]
  rfl

@[simp] theorem deg_zero : (0 : R.Twist).deg = 0 := by
  simpa using (deg_add (0 : R.Twist) 0).symm

@[simp] theorem deg_neg (D : R.Twist) : (-D).deg = - D.deg :=
  eq_neg_of_add_eq_zero_left (by rw [← deg_add, neg_add_cancel, deg_zero])

@[simp] theorem deg_sub (D E : R.Twist) : (D - E).deg = D.deg - E.deg := by
  simp [sub_eq_add_neg]

@[simp] theorem deg_sum {ι : Type*} (S : Finset ι) (f : ι → R.Twist) :
    (∑ i ∈ S, f i).deg = ∑ i ∈ S, (f i).deg :=
  map_sum (⟨⟨deg, deg_zero⟩, deg_add⟩ : R.Twist →+ ℝ) f S

theorem deg_mono : Monotone (@deg R) := fun _ _ h => Form.deg_mono h

end Twist

@[simp] theorem Place.deg_twist (v : R.Place) (a : ℝ) :
    (v.twist a).deg = v.weight * a :=
  v.path_deg a

namespace Bundle

variable (A : R.Bundle) (D : R.Twist)

@[simp] theorem deg_twist : (A.twist D).deg = A.deg + D.deg * A.rank := by
  rw [← deg_form, form_twist, Form.vadd_def, Form.deg_reframe, Form.deg_tensor,
    R.rank_unit, one_mul, deg_form]
  rfl

@[simp] theorem rank_twist : (A.twist D).rank = A.rank := rfl


private theorem le_d_twist (X : A.Cut) :
    A.d X + (D.deg * R.rank X.obj : ℝ) ≤ (A.twist D).d X := by
  by_cases hx : A.Rational X
  · have hu : R.rank (⊤ : Sb (tUnit R.G)).obj = 1 :=
      ((len R.G).sb_top _).trans R.rank_unit
    rw [← d_form (A.twist D)]
    unfold twist
    rw [← reframe_form]
    nth_rw 3 [← X.runit_push_tensor]
    rw [Form.d_reframe_push, d_form, d_tensor hx D.form.rep.rational_top, hu,
      EReal.coe_one, mul_one, d_top, ← EReal.coe_mul]
    exact le_rfl
  rw [d_eq_bot.mpr hx, EReal.bot_add]
  exact bot_le

theorem d_twist (X : A.Cut) :
    (A.twist D).d X = A.d X + (D.deg * R.rank X.obj : ℝ) := by
  refine le_antisymm ?_ (A.le_d_twist D X)
  have h := (A.twist D).le_d_twist (-D) X
  rw [← d_form ((A.twist D).twist (-D)), form_twist, form_twist, ← add_vadd,
    ← Twist.form_add, neg_add_cancel, Twist.form_zero, zero_vadd, d_form] at h
  refine le_trans ?_ (add_le_add h le_rfl)
  rw [add_assoc, ← EReal.coe_add, Twist.deg_neg, neg_mul, neg_add_cancel, EReal.coe_zero, add_zero]

@[simp] theorem rational_twist (X : A.Cut) :
    (A.twist D).Rational X ↔ A.Rational X := by
  rw [← d_ne_bot, ← d_ne_bot, d_twist]
  simp [-EReal.coe_mul]

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

