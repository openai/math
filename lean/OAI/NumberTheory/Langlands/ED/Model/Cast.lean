module

public import OAI.NumberTheory.Langlands.ED.Model
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange

/-! # The coordinatewise identification of the two base changes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Model

open _root_.CategoryTheory AG

def castPoint {k : Type} [Field k] (α β : K0 →+* k) {A} :
    C (restrictAlg α A) → C (restrictAlg β A)
  | ⟨⟨⟨(), p⟩, y⟩, h⟩ => ⟨⟨⟨(), p⟩, y⟩, h⟩

def castMap {k : Type} [Field k] (α β : K0 →+* k) :
    C.baseChange α ⟶ C.baseChange β where
  app := castPoint α β
  naturality _ _ := rfl

def castIso {k : Type} [Field k] (α β : K0 →+* k) :
    C.baseChange α ≅ C.baseChange β where
  hom := castMap α β
  inv := castMap β α
  hom_inv_id := rfl
  inv_hom_id := rfl

end OAI.NumberTheory.Langlands.ED.Model
