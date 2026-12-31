module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.ExistBasic
public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Restriction of a local system to a fabric
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

set_option autoImplicit false
open scoped Ac

namespace Fabric
variable {R : Ac.{0}} [Tensor R] [Rows R] (F : Fabric R)

variable {t : Bool}

/-- Pullback to a fabric, in original coordinates (same reference). -/
def pull (S : LMS R t) : LMS F.C t where
  Pt A := S (F.drop A)
  complete h A := S.complete h (F.drop A)
  cat h A := S.cat h (F.drop A)
  mass A := S.mass (F.drop A)
  rk_zero A := S.rk_zero (F.drop A)
  act e := S.act (F.dropIso e)
  sum h := S.sum (F.same h)
  mul := S.mul
  act_refl := S.act_refl
  act_trans e f := S.act_trans (F.dropIso e) (F.dropIso f)
  act_zero e := S.act_zero (F.dropIso e)
  act_sum e f h := S.act_sum (F.dropIso e) (F.dropIso f) (F.same h)
  act_sumAssoc h k := S.act_sumAssoc (F.same h) (F.same k)
  act_sumComm h := S.act_sumComm (F.same h)
  sum_zero_zero h := S.sum_zero_zero (F.same h)
  act_mul e f := S.act_mul (F.dropIso e) (F.dropIso f)
  act_mulAssoc := S.act_mulAssoc
  act_mulComm := S.act_mulComm
  act_oneMul := S.act_oneMul
  act_mulOne := S.act_mulOne
  act_sumMul h := S.act_sumMul (F.same h)
  act_mulSum h := S.act_mulSum (F.same h)
  mul_zero_zero A B := S.mul_zero_zero (F.drop A) (F.drop B)
  rk_act e := S.rk_act (F.dropIso e)
  act_shift e := S.act_shift (F.dropIso e)
  act_mono e := S.act_mono (F.dropIso e)
  rk_sum h := S.rk_sum (F.same h)
  sum_shift h := S.sum_shift (F.same h)
  sum_sup h := S.sum_sup (F.same h)
  rk_mul := S.rk_mul
  shift_mul := S.shift_mul
  mul_sup_left := S.mul_sup_left
  sum_interval h := S.sum_interval (F.same h)
  gap_shear := S.gap_shear

variable {S : LMS R t} {A : Row F.C}

/-- View a restricted point as the underlying point. -/
def view (x : F.pull S A) : S (F.drop A) := x

/-- View an underlying point on the restricted row. -/
def seat (x : S (F.drop A)) : F.pull S A := x

@[simp] theorem seat_view (x : F.pull S A) : F.seat (F.view x) = x := rfl
@[simp] theorem view_seat (x : S (F.drop A)) : F.view (F.seat x) = x := rfl

theorem view_injective : Function.Injective (fun x : F.pull S A => F.view x) := fun _ _ h => h

end Fabric
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
