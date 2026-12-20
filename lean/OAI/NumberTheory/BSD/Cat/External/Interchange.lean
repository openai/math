module
public import OAI.NumberTheory.BSD.Cat.External.Tensor
public import OAI.NumberTheory.BSD.Cat.Interchange

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]

@[implicit_reducible]
def interchange (X Y Z T : P.External) :
    (X ⊗ₓ Y) ⊗ₓ (Z ⊗ₓ T) ≅ₓ (X ⊗ₓ Z) ⊗ₓ (Y ⊗ₓ T) where
  fin i := Obj.interchange (X.fin i) (Y.fin i) (Z.fin i) (T.fin i)
  lim := Obj.interchange X.lim Y.lim Z.lim T.lim
  link :=
    let m := (assoc Y Z T).symm.trans (((braid Y Z).tens (.refl T)).trans (assoc Z Y T))
    ((assoc X Y _).trans (((Iso.refl X).tens m).trans (assoc X _ _).symm)).link

@[simp, extproj] theorem interchange_fin (X Y Z T : P.External) (i : ι) :
    (interchange X Y Z T).fin i =
    Obj.interchange (X.fin i) (Y.fin i) (Z.fin i) (T.fin i) := rfl

@[simp, extproj] theorem interchange_lim (X Y Z T : P.External) :
    (interchange X Y Z T).lim = Obj.interchange X.lim Y.lim Z.lim T.lim := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
