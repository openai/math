module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi

/-! Registers tensor. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Back.Cut}

theorem Register.of_iso [W.Strict] (a : W.Register A) {f : W.C.Arr}
    (hf : f :ₒ A ⟶ B) (i : f.Iso) : W.Register B :=
  ⟨a.neutral.of_iso hf i, a.pos.trans_eq (W.r_iso hf i)⟩

theorem Register.of_back [BackAPI] [W.Strict] (a : W.Register A) {f : W.C.Back.Arr}
    (hf : f :ₒ A.back ⟶ B.back) (i : f.Iso) : W.Register B :=
  a.of_iso (by wt) i.front.inv

variable [W.Metric] [W.TensorCompat]

@[wt] theorem Register.mul (a : W.Register A) (b : W.Register B) :
    W.Register (A * B) :=
  ⟨a.neutral.mul b.neutral, by rw [r_mul]; exact mul_pos a.pos b.pos⟩

@[wt] theorem register_one (W : Coh) [W.Metric] [W.TensorCompat] : W.Register 1 :=
  ⟨W.neutral_one, by rw [r_one]; exact zero_lt_one⟩

@[wt] theorem Free.mul [BackAPI] [W.Strict] (x : W.Free A X) (y : W.Free B Y) :
    W.Free (A * B) (X * Y) := by
  refine ⟨x.toRegular.mul y.toRegular, x.neutral.mul y.neutral, ?_⟩
  rw [x.cost_mul y.toRegular, x.cost, y.cost, mul_zero, zero_mul, add_zero]

end OAI.NumberTheory.BSD.RADCOM.Coh
