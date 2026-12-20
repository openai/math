module

public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Middle-four interchange
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor]

/-- Middle-four interchange: identify `(X ⊗ₒ Y) ⊗ₒ (Z ⊗ₒ T)` with
`(X ⊗ₒ Z) ⊗ₒ (Y ⊗ₒ T)` by swapping the two middle slots. -/
def interchange (X Y Z T : C.Obj) :
    (X ⊗ₒ Y) ⊗ₒ (Z ⊗ₒ T) ≅ₒ (X ⊗ₒ Z) ⊗ₒ (Y ⊗ₒ T) :=
  let mid := (Y.assoc Z T).symm.trans (((Y.braid Z).tens (.refl T)).trans (Z.assoc Y T))
  (X.assoc Y _).trans (((Iso.refl X).tens mid).trans (X.assoc _ _).symm)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
