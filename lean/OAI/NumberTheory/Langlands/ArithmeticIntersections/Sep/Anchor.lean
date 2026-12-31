module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Changing the basepoint of a local system
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

set_option autoImplicit false

/-- Basepoint family. -/
structure Anchor {R : Ac.{0}} [Tensor R] [Rows R] (S : LMS R) where
  mark (A) : S A
  unit : mark 1 = 0
  mul (A B) : mark (A * B) = S.mul (mark A) (mark B)
  sum {A B} (h : Row.Same A B) : mark h.sum = S.sum h (mark A) (mark B)
  act {A B} (e : Row.Iso A B) : mark B = S.act e (mark A)

namespace Anchor

section
variable {X : Type}

/-- New origin and adjusted valuation. -/
def At (_ : X) := X
def high (o x : X) : At o := x
def low {o : X} (x : At o) : X := x

instance (o : X) : Zero (At o) := ⟨o⟩

instance [MetricSpace X] (o : X) : MetricSpace (At o) := ‹MetricSpace X›

variable [Lattice X]

instance (o : X) : Lattice (At o) := ‹Lattice X›

variable [Ranked X]

instance (o : X) : Ranked (At o) where
  rk x := rk (low x) - rk o
  rk_strictMono := fun _ _ h => sub_lt_sub_right (rk_strictMono (α := X) h) _
  rk_sup_add_rk_inf x y := by
    change rk (low x ⊔ low y) - _ + (rk (low x ⊓ low y) - _) = _
    rw [sub_add_sub_comm, rk_sup_add_rk_inf, ← sub_add_sub_comm]

variable {o : X}

theorem at_rk (x : At o) : rk x = rk (low x) - rk o := rfl

theorem at_gap (x y : At o) : gap x y = gap (low x) (low y) := by
  change _ - _ = rk (low x) - rk (low (x ⊓ y))
  rw [at_rk, at_rk, sub_sub_sub_cancel_right]

variable [BT X]

instance (o : X) : BT (At o) where
  mass := BT.mass X
  mass_nonneg := BT.mass_nonneg (X := X)
  shift x t := high o (shift (low x) t)
  shift_zero x := shift_zero (low x)
  shift_shift x := shift_shift (low x)
  shift_mono h := shift_mono (X := X) h
  rk_shift x t := by
    rw [at_rk, at_rk]
    change rk (shift (low x) t) - _ = _
    rw [rk_shift, add_sub_right_comm]
  integrable_gap x y := by
    simp_rw [at_gap]
    exact BT.integrable_gap (low x) (low y)

instance [MetricSpace X] [BTMetric X] (o : X) : BTMetric (At o) where
  dist_eq_d₂ x y := by
    unfold d₂
    simp_rw [at_gap]
    exact dist_eq_d₂ (low x) (low y)

end

variable {R : Ac.{0}} [Tensor R] [Rows R] {S : LMS R} (a : Anchor S)

/-- Change origin. -/
def system : LMS R where
  Pt A := At (a.mark A)
  zero := inferInstance
  metric := inferInstance
  lattice := inferInstance
  ranked := inferInstance
  bt := inferInstance
  btMetric := inferInstance
  complete := S.complete
  cat := S.cat
  mass := S.mass
  rk_zero A := sub_self (rk (a.mark A))
  act e x := high _ (S.act e (low x))
  sum h x y := high _ (S.sum h (low x) (low y))
  mul x y := high _ (S.mul (low x) (low y))
  act_refl := S.act_refl
  act_trans := S.act_trans
  act_zero e := (a.act e).symm
  act_sum := S.act_sum
  act_sumAssoc := S.act_sumAssoc
  act_sumComm := S.act_sumComm
  sum_zero_zero h := (a.sum h).symm
  act_mul := S.act_mul
  act_mulAssoc := S.act_mulAssoc
  act_mulComm := S.act_mulComm
  act_oneMul x := by
    change S.act (.oneMul _) (S.mul (a.mark 1) (low x)) = low x
    rw [a.unit, S.act_oneMul]
  act_mulOne x := by
    change S.act (.mulOne _) (S.mul (low x) (a.mark 1)) = low x
    rw [a.unit, S.act_mulOne]
  act_sumMul := S.act_sumMul
  act_mulSum := S.act_mulSum
  mul_zero_zero A B := (a.mul A B).symm
  rk_act {A B} e x := by
    change rk (S.act e (low x)) - rk (a.mark B) = rk (low x) - rk (a.mark A)
    rw [S.rk_act, ← S.rk_act e (a.mark A), ← a.act e]
  act_shift := S.act_shift
  act_mono := S.act_mono
  rk_sum {A B} h x y := by
    change _ * (rk (S.sum h (low x) (low y)) - rk (a.mark h.sum)) =
      _ * (rk (low x) - rk (a.mark A)) + _ * (rk (low y) - rk (a.mark B))
    rw [a.sum h, mul_sub, S.rk_sum, S.rk_sum, mul_sub, mul_sub, sub_add_sub_comm]
  sum_shift := S.sum_shift
  sum_sup := S.sum_sup
  rk_mul {A B} x y := by
    change rk (S.mul (low x) (low y)) - rk (a.mark (A * B)) =
      rk (low x) - rk (a.mark A) + (rk (low y) - rk (a.mark B))
    rw [a.mul A B, S.rk_mul, S.rk_mul, sub_add_sub_comm]
  shift_mul := S.shift_mul
  mul_sup_left := S.mul_sup_left
  sum_interval := S.sum_interval
  gap_shear x y := by
    rw [at_gap, at_gap]
    exact S.gap_shear (low x) (low y)

end Anchor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
