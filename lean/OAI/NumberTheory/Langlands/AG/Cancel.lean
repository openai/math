module

public import OAI.NumberTheory.Langlands.AG.BivCore

/-!
# Cancellation of proper morphisms
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

/-- Additional assumption: if a composite is proper its first factor
is proper provided the second factor is representable.
E.g. when good spaces are separated. -/
class ProperCancel (C : Type 1) [Category.{1} C] [BM C] : Prop where
  proper_of_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    BProper (f ≫ g) → BRep g → BProper f

lemma BProper.of_comp {C : Type 1} [Category.{1} C] [BM C] [ProperCancel C]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : BProper (f ≫ g)) (hg : BRep g) : BProper f :=
  ProperCancel.proper_of_comp h hg

end OAI.NumberTheory.Langlands.AG
