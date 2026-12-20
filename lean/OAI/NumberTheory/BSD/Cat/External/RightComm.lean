module
public import OAI.NumberTheory.BSD.Cat.External.Tensor
public import OAI.NumberTheory.BSD.Cat.TensorRightComm

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]

@[implicit_reducible]
def rightComm (X Y Z : P.External) : (X ⊗ₓ Y) ⊗ₓ Z ≅ₓ (X ⊗ₓ Z) ⊗ₓ Y where
  fin i := Obj.rightComm (X.fin i) (Y.fin i) (Z.fin i)
  lim := Obj.rightComm X.lim Y.lim Z.lim
  link := ((assoc X Y Z).trans
    (((Iso.refl X).tens (braid Y Z)).trans (assoc X Z Y).symm)).link

theorem rightComm_hom (X Y Z : P.External) :
    (rightComm X Y Z).hom =
    (assoc X Z Y).symm.hom ∘ₓ X.id ⊗ₕₓ (braid Y Z).hom ∘ₓ (assoc X Y Z).hom := rfl

@[simp, extproj] theorem rightComm_fin (X Y Z : P.External) (i : ι) :
    (rightComm X Y Z).fin i = Obj.rightComm (X.fin i) (Y.fin i) (Z.fin i) := rfl

@[simp, extproj] theorem rightComm_lim (X Y Z : P.External) :
    (rightComm X Y Z).lim = Obj.rightComm X.lim Y.lim Z.lim := rfl

theorem rightComm_nat {X X' Y Y' Z Z' : P.External}
    (f : X ⟶ₓ X') (g : Y ⟶ₓ Y') (h : Z ⟶ₓ Z') :
    (rightComm X' Y' Z').hom ∘ₓ (f ⊗ₕₓ g) ⊗ₕₓ h =
      (f ⊗ₕₓ h) ⊗ₕₓ g ∘ₓ (rightComm X Y Z).hom := by
  ext i : 1
  dsimp only [extproj]
  exact Obj.rightComm_nat ..

@[simp] theorem rightComm_symm (X Y Z : P.External) :
    (rightComm X Y Z).symm = rightComm X Z Y :=
  Iso.ext fun _ => Obj.rightComm_symm ..

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
