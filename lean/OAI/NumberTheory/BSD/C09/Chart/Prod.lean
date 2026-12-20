module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

/-! Product reassociation and swap on stages. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {G : Stage} (X Y Z : G.Obj)

def prodAssoc : (X ×ₒ Y) ×ₒ Z ≅ₒ X ×ₒ (Y ×ₒ Z) :=
  ⟨((X.fst Y).comp (fst _ _)).prod (((X.snd Y).comp (fst _ _)).prod (snd _ _)),
   (Equiv.prodAssoc X Y Z).bijective⟩

@[simp] lemma prodAssoc_apply (p : (X ×ₒ Y) ×ₒ Z) :
    prodAssoc X Y Z p = (p.1.1, p.1.2, p.2) := rfl

def prodComm : X ×ₒ Y ≅ₒ Y ×ₒ X :=
  ⟨(X.snd Y).prod (X.fst Y), (Equiv.prodComm X Y).bijective⟩

@[simp] lemma prodComm_apply (p : X ×ₒ Y) : prodComm X Y p = (p.2, p.1) := rfl

@[simp] lemma prodAssoc_symm_apply (p : X ×ₒ (Y ×ₒ Z)) :
    (prodAssoc X Y Z).symm p = ((p.1, p.2.1), p.2.2) :=
  (prodAssoc X Y Z).symm_apply_apply ((p.1,p.2.1),p.2.2)

@[simp] lemma prodComm_symm : (prodComm X Y).symm = prodComm Y X :=
  Iso.ext fun p => (prodComm X Y).symm_apply_apply (p.2,p.1)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
