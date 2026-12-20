module
public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.Cat.TensorRightComm

/-! # Exchange of the last two bundle factors -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AC.Bundle
open ShaFiniteness Stage

variable {A : AC} [A.Tensor]
variable (X Y Z : A.Bundle)

def rightComm : (X ⊗ᵦ Y) ⊗ᵦ Z ≅ᵦ (X ⊗ᵦ Z) ⊗ᵦ Y :=
  (assoc X Y Z).trans (((Iso.refl X).tens (braid Y Z)).trans (assoc X Z Y).symm)

@[simp] theorem rightComm_obj :
    (rightComm X Y Z).obj = Obj.rightComm X.obj Y.obj Z.obj := rfl
@[simp] theorem rightComm_fiber :
    (rightComm X Y Z).fiber = Obj.rightComm X.fiber Y.fiber Z.fiber := rfl

theorem rightComm_hom :
    (rightComm X Y Z).hom =
    (assoc X Z Y).symm.hom ∘ᵦ X.id ⊗ₕᵦ (braid Y Z).hom ∘ᵦ (assoc X Y Z).hom := rfl

@[simp] theorem rightComm_symm :
    (rightComm X Y Z).symm = rightComm X Z Y :=
  Iso.ext (Obj.rightComm_symm X.obj Y.obj Z.obj)

@[simp] theorem rightComm_rightComm :
    (rightComm X Z Y).hom ∘ᵦ (rightComm X Y Z).hom = ((X ⊗ᵦ Y) ⊗ᵦ Z).id :=
  Hom.ext (Obj.rightComm_rightComm X.obj Y.obj Z.obj)

theorem assoc_rightComm :
    (assoc X Z Y).hom ∘ᵦ (rightComm X Y Z).hom =
      X.id ⊗ₕᵦ (braid Y Z).hom ∘ᵦ (assoc X Y Z).hom := by
  rw [rightComm_hom, ← Hom.comp_assoc]
  simp

variable {X Y Z} {X' Y' Z' W : A.Bundle}
variable (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') (h : Z ⟶ᵦ Z')

theorem rightComm_nat :
    (rightComm X' Y' Z').hom ∘ᵦ (f ⊗ₕᵦ g) ⊗ₕᵦ h =
      (f ⊗ₕᵦ h) ⊗ₕᵦ g ∘ᵦ (rightComm X Y Z).hom :=
  Hom.ext (Obj.rightComm_nat f.obj g.obj h.obj)

theorem rightComm_nat_assoc (q : W ⟶ᵦ (X ⊗ᵦ Y) ⊗ᵦ Z) :
    (rightComm X' Y' Z').hom ∘ᵦ (f ⊗ₕᵦ g) ⊗ₕᵦ h ∘ᵦ q =
      (f ⊗ₕᵦ h) ⊗ₕᵦ g ∘ᵦ (rightComm X Y Z).hom ∘ᵦ q := by
  rw [← Hom.comp_assoc, rightComm_nat, Hom.comp_assoc]

end OAI.NumberTheory.BSD.AC.Bundle
