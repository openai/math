module

public import OAI.NumberTheory.BSD.Cat.Tensor
import OAI.NumberTheory.BSD.Cat.Wire.Bridge
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Unitor laws
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open CategoryTheory MonoidalCategory
open scoped BSD.Cat.Wire.Bridge

variable {C : Stage} [C.Tensor]

theorem unitLeft_tens (X Y : C.Obj) :
    (X ⊗ₒ Y).unitLeft.hom =
    X.unitLeft.hom ⊗ₕ Y.id ∘ₒ (C.unit.assoc X Y).symm.hom :=
  leftUnitor_tensor_hom X Y

theorem unitRight_tens (X Y : C.Obj) :
    (X ⊗ₒ Y).unitRight.hom =
    X.id ⊗ₕ Y.unitRight.hom ∘ₒ (X.assoc Y C.unit).hom :=
  rightUnitor_tensor_hom X Y

theorem unitLeft_tens_symm (X Y : C.Obj) :
    (X ⊗ₒ Y).unitLeft.symm.hom =
    (C.unit.assoc X Y).hom ∘ₒ X.unitLeft.symm.hom ⊗ₕ Y.id :=
  leftUnitor_tensor_inv X Y

theorem unitRight_tens_symm (X Y : C.Obj) :
    (X ⊗ₒ Y).unitRight.symm.hom =
    (X.assoc Y C.unit).symm.hom ∘ₒ X.id ⊗ₕ Y.unitRight.symm.hom :=
  rightUnitor_tensor_inv X Y

theorem unitLeft_tens_assoc (X Y : C.Obj) :
    (X ⊗ₒ Y).unitLeft.hom ∘ₒ (C.unit.assoc X Y).hom = X.unitLeft.hom ⊗ₕ Y.id :=
  (leftUnitor_whiskerRight X Y).symm

theorem unitRight_tens_assoc_symm (X Y : C.Obj) :
    (X ⊗ₒ Y).unitRight.hom ∘ₒ (X.assoc Y C.unit).symm.hom = X.id ⊗ₕ Y.unitRight.hom :=
  (whiskerLeft_rightUnitor X Y).symm

theorem unitLeft_braid (X : C.Obj) :
    X.unitLeft.hom ∘ₒ (X.braid C.unit).hom = X.unitRight.hom :=
  braiding_leftUnitor X

theorem unitRight_braid (X : C.Obj) :
    X.unitRight.hom ∘ₒ (C.unit.braid X).hom = X.unitLeft.hom :=
  braiding_rightUnitor X

theorem unitLeft_unit :
    C.unit.unitLeft.hom = C.unit.unitRight.hom :=
  unitors_equal (C := C.Obj)

theorem unitLeft_unit_symm :
    C.unit.unitLeft.symm.hom = C.unit.unitRight.symm.hom :=
  unitors_inv_equal (C := C.Obj)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
