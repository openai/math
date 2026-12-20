module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Strictly commuting factors
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob Cut

variable {C : Sheet} [C.Tensor] {Z : C.Ob}

theorem Arr.mul_comm_of_central {f : C.Arr}
    (s : f.src.Central) (t : f.tgt.Central) (g : C.Arr) :
    f * g = g * f :=
  commute_of_apart (s _) (t _)

theorem Arr.On.mul_comm {f : C.Arr} {X Y : C.Ob} (hf : f :ₒ X ⟶ Y)
    (s : X.Central) (t : Y.Central) (g : C.Arr) :
    f * g = g * f :=
  mul_comm_of_central (hf.src.symm ▸ s) (hf.tgt.symm ▸ t) g

namespace Ob.Central

theorem mul_comm (h : Z.Central) (X) : Z * X = X * Z := (h _).eq

theorem id_comm (h : Z.Central) (f) : Z.id * f = f * Z.id :=
  On.mul_comm (by wt) h h f

theorem swap_mul_left (h : Z.Central) (X Y : C.Ob) :
    (Z * X).swap Y = Z.id * X.swap Y := by
  rw [Ob.swap_mul_left, (h _).swap, ← id_mul]
  rwₒ [id_comp]

theorem swap_mul_right (h : Z.Central) (X Y : C.Ob) :
    X.swap (Z * Y) = Z.id * X.swap Y := by
  rw [Ob.swap_mul_right, (h _).symm.swap, ← id_mul, ← h.mul_comm X]
  rwₒ [comp_id]

variable [C.Rectangle]

theorem cut_comm (h : Z.Central) {U : C.Cut} (u : U ≤ Z.full) (V : C.Cut) :
    U * V = V * U := by
  induction V using Cut.induction_sup with
  | single _ _ v => exact (h _).commute_cut u v
  | sup _ _ ih ih' => rw [mul_sup_cut, sup_mul_cut, ih, ih']

theorem full_comm (h : Z.Central) (V) : Z.full * V = V * Z.full :=
  h.cut_comm le_rfl V

end Ob.Central
end OAI.NumberTheory.BSD.RADCOM.Sheet
