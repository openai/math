module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Spec
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayAPI

/-!
# Tensor display formulas
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}

namespace Realizes
variable [C.Tensor] [C.Rectangle] (r : P.Realizes F)
include r

theorem cut_left (A) (y : P.Cut B) :
    F.cut (P.left A y) = (F.obj A).full * F.cut y := by
  rw [left, F.cut_map, r.arr_braid, r.cut_right,
    Rectangle.map_swap (F.cut_full y) le_rfl]

theorem cut_box [C.PureRects] (x : P.Cut A) (y : P.Cut B) :
    F.cut (P.box x y) = F.cut x * F.cut y := by
  rw [box, F.cut_inf, r.cut_right, r.cut_left,
    PureRects.exchange (F.cut_full _) (F.cut_full _)]

end Realizes

/-- Biproduct on cuts under a strict display. -/
theorem cut_plus (h : F.Strict) (x : P.Cut A) (y : P.Cut B) :
    F.cut (P.plus x y) = (F.obj A).box (F.obj B) (F.cut x) (F.cut y) := by
  rw [plus, block, F.cut_sup, F.cut_map, F.cut_map, h.arr_inl, h.arr_inr]; rfl

end OAI.NumberTheory.BSD.RADCOM.Carpet
