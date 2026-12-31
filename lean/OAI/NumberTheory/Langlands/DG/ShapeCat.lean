module

public import OAI.NumberTheory.Langlands.DG.Restrict

/-! Category of shapes (semantic preservation of markings). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

noncomputable instance : Category.{0} Shape where
  Hom := Shape.Hom
  id := Shape.Hom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end OAI.NumberTheory.Langlands.DG
