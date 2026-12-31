module

public import OAI.NumberTheory.Langlands.AG.GD.Basic

/-! Discrete groupoid -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

namespace GD

def discrete (X : Space k) : GD X where
  arr := X
  src := 𝟙 X
  tgt := 𝟙 X
  id := 𝟙 X
  inv := 𝟙 X
  comp a _ _ := a
  map_comp _ _ _ _ := rfl
  src_id _ := rfl
  tgt_id _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h
  id_comp _ _ h := h
  comp_id _ _ _ := rfl
  comp_inv _ _ := rfl
  inv_comp _ _ := rfl
  assoc _ _ _ _ _ := rfl

/-- Canonical functor out of discrete groupoid -/
def fromDiscrete (H : GD Y) (f : X ⟶ Y) : Map (discrete X) H f where
  arr := f ≫ H.id
  src _ := H.src_id _
  tgt _ := H.tgt_id _
  comp _ _ _ := (H.comp_id _ _ _).symm

end GD
end OAI.NumberTheory.Langlands.AG
