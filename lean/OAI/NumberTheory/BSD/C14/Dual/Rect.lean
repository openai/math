module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.Cat.Qlen

/-!
A rectangle on dual cut lattices. Absolute lengths need not be normalized.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Rect

variable {L M P : Type*} [ValLat L] [BoundedOrder L]
  [ValLat M] [BoundedOrder M] [ValLat P] [BoundedOrder P]
  (R : Rect L M P)

def dual : Rect Lᵒᵈ Mᵒᵈ Pᵒᵈ where
  left := BoundedLatticeHom.dual R.left
  right := BoundedLatticeHom.dual R.right
  box x y := toDual (R.cross (ofDual x) (ofDual y))
  len_box x y := R.codim_cross (ofDual x) (ofDual y)
  len_bot_left := qlen_top (L := L)
  len_bot_right := qlen_top (L := M)

@[simp] theorem ofDual_dual_left (x) :
    ofDual (R.dual.left x) = R.left (ofDual x) := rfl

@[simp] theorem ofDual_dual_right (y) :
    ofDual (R.dual.right y) = R.right (ofDual y) := rfl

@[simp] theorem ofDual_dual_box (x y) :
    ofDual (R.dual.box x y) = R.cross (ofDual x) (ofDual y) := rfl

@[simp] theorem ofDual_dual_cross (x y) :
    ofDual (R.dual.cross x y) = R.box (ofDual x) (ofDual y) :=
  (R.box_eq_inf _ _).symm

theorem dual_swap : R.swap.dual = R.dual.swap := ext rfl rfl

end OAI.NumberTheory.BSD.Rect
