import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import OAI.CategoryTheory.TensorCoherence

/-!
The tensor product gives a symmetric monoidal structure on small differential graded categories.
-/

namespace OAI.CategoryTheory.DGCat

noncomputable section

namespace DGCategory
open _root_.CategoryTheory MonoidalCategory

instance instCategory : CategoryTheory.Category _root_.OAI.CategoryTheory.DGCat.DGCategory where
  Hom := DGFunctor
  id := DGFunctor.id
  comp f g := DGFunctor.comp g f
  id_comp  _ := DGFunctor.comp_id _
  comp_id := DGFunctor.id_comp
  assoc _ _ _ := (DGFunctor.comp_assoc ..).symm

open TensorUnit DGFunctor

instance instMonoidal : MonoidalCategory _root_.OAI.CategoryTheory.DGCat.DGCategory where
  tensorObj := DGCategory.tensor
  whiskerLeft A _ _ F := DGFunctor.tensor (DGFunctor.id A) F
  whiskerRight F A := DGFunctor.tensor F (DGFunctor.id A)
  tensorHom := DGFunctor.tensor
  tensorUnit := TensorUnit.oneObj
  associator A B C := ⟨DGFunctor.associator A B C, DGFunctor.associatorInv A B C, DGFunctor.associatorInv_associator .., DGFunctor.associator_associatorInv ..⟩
  leftUnitor A := ⟨leftUnitor A, leftUnitorInv A, inv_leftUnitor .., DGFunctor.leftUnitor_inv ..⟩
  rightUnitor A := ⟨rightUnitor A, rightUnitorInv A, inv_rightUnitor .., DGFunctor.rightUnitor_inv ..⟩
  tensorHom_def f g := by
    change DGFunctor.tensor f g = DGFunctor.comp (DGFunctor.tensor (DGFunctor.id _) g)
      (DGFunctor.tensor f (DGFunctor.id _))
    rw [tensor_comp, DGFunctor.id_comp, DGFunctor.comp_id]
  id_tensorHom_id := tensor_id
  tensorHom_comp_tensorHom f f' g g' := tensor_comp ..
  whiskerLeft_id A B := tensor_id ..
  id_whiskerRight A B := tensor_id ..
  associator_naturality f g t := associator_natural ..
  leftUnitor_naturality f := leftUnitor_natural _
  rightUnitor_naturality f := rightUnitor_natural _
  pentagon A B C D := by

    change DGFunctor.comp (DGFunctor.comp (DGFunctor.tensor (DGFunctor.id A) (associator B C D))
        (associator A (B.tensor C) D)) (DGFunctor.tensor (associator A B C) (DGFunctor.id D)) = _
    rw [DGFunctor.comp_assoc, DGFunctor.pentagon A B C D |>.symm]; rfl
  triangle A B := DGFunctor.triangle ..

instance instBraided : BraidedCategory _root_.OAI.CategoryTheory.DGCat.DGCategory where
  braiding A B := ⟨DGFunctor.braiding A B, DGFunctor.braiding B A, DGFunctor.braiding_braiding .., DGFunctor.braiding_braiding ..⟩
  braiding_naturality_left := fun f Z => braiding_natural ..
  braiding_naturality_right := fun X {_ _} F => braiding_natural (DGFunctor.id X) F
  hexagon_forward X Y Z := by

    change DGFunctor.comp (DGFunctor.comp (DGFunctor.associator Y Z X)
        (DGFunctor.braiding X (Y.tensor Z))) (DGFunctor.associator X Y Z) =
      DGFunctor.comp (DGFunctor.comp (DGFunctor.tensor (DGFunctor.id Y) (DGFunctor.braiding X Z)) (DGFunctor.associator Y X Z)) (DGFunctor.tensor (DGFunctor.braiding X Y) (DGFunctor.id Z))
    rw [comp_assoc, comp_assoc, hexagon]
  hexagon_reverse X Y Z := by
    change DGFunctor.comp (DGFunctor.comp (DGFunctor.associatorInv Z X Y)
        (DGFunctor.braiding (X.tensor Y) Z)) (DGFunctor.associatorInv X Y Z) =
      DGFunctor.comp (DGFunctor.comp (DGFunctor.tensor (DGFunctor.braiding X Z) (DGFunctor.id Y)) (DGFunctor.associatorInv X Z Y)) (DGFunctor.tensor (DGFunctor.id X) (DGFunctor.braiding Y Z))
    rw [comp_assoc, comp_assoc, hexagon_inv]

instance instSymmetric : SymmetricCategory _root_.OAI.CategoryTheory.DGCat.DGCategory where
  symmetry _ _ := braiding_braiding ..

end DGCategory

end

end OAI.CategoryTheory.DGCat
