module

public import OAI.NumberTheory.Langlands.AG.AbsBox

/-!
# Changing the base of a product
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Space

variable {k : Type} [CommRing k] {X Y Z : Space k}

def portage (Z : Space k) (f : X ⟶ Y) : X ×ₛ Z ⟶ Y ×ₛ Z :=
  prod.lift (prod.fst ≫ f) prod.snd

lemma pb_portage (Z : Space k) (f : X ⟶ Y) :
    IsPullback prod.fst (portage Z f) f prod.fst :=
  rect_factor (prod.isPullback ..) (prod.isPullback ..) rfl rfl

end OAI.NumberTheory.Langlands.AG.Space
