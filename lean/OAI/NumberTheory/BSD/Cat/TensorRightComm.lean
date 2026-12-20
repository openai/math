module
public import OAI.NumberTheory.BSD.Cat.TensorBasic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {C : Stage} [C.Tensor]

def rightComm (X Y Z : C.Obj) : (X ⊗ₒ Y) ⊗ₒ Z ≅ₒ (X ⊗ₒ Z) ⊗ₒ Y :=
  (assoc X Y Z).trans (((Iso.refl X).tens (braid Y Z)).trans (assoc X Z Y).symm)

theorem rightComm_hom (X Y Z : C.Obj) :
    (rightComm X Y Z).hom =
    (assoc X Z Y).symm.hom ∘ₒ X.id ⊗ₕ (braid Y Z).hom ∘ₒ (assoc X Y Z).hom := rfl

variable {X X' Y Y' Z Z' : C.Obj}

theorem rightComm_sq (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    Sq (rightComm X Y Z).hom (rightComm X' Y' Z').hom
      ((f ⊗ₕ g) ⊗ₕ h) ((f ⊗ₕ h) ⊗ₕ g) :=
  (assoc_sq f g h).vert
    (((Sq.vid f).tens (braid_sq g h)).vert (assoc_sq f h g).vinv)

theorem rightComm_nat (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    (rightComm X' Y' Z').hom ∘ₒ (f ⊗ₕ g) ⊗ₕ h =
      (f ⊗ₕ h) ⊗ₕ g ∘ₒ (rightComm X Y Z).hom :=
  (rightComm_sq f g h).w

@[simp] theorem rightComm_symm (X Y Z : C.Obj) :
    (rightComm X Y Z).symm = rightComm X Z Y := by
  ext x
  apply (rightComm X Y Z).injective
  rw [Iso.apply_symm_apply]
  simp [rightComm, show (Iso.refl X).hom = X.id from rfl]

@[simp] theorem rightComm_rightComm (X Y Z : C.Obj) :
    (rightComm X Z Y).hom ∘ₒ (rightComm X Y Z).hom = ((X ⊗ₒ Y) ⊗ₒ Z).id := by
  rw [← rightComm_symm]
  exact Hom.ext (rightComm X Y Z).symm_apply_apply

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
