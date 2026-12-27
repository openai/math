module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
Closure of subdivision under limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars


open CategoryTheory Limits

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C]


lemma Subdivision.limit [HasZeroMorphisms C]
    {J : Type*} [Category* J] [HasLimitsOfShape J C]
    (X : J ⥤ Subtype p ⥤ C) (h : ∀ j, Subdivision (X.obj j)) :
    Subdivision (limit X) := by
  have a : Subdivision X.flip := {
    empty := fun A e => Functor.isZero _ fun j => (h j).empty A e
    pullback := fun c hc => .of_forall_isPullback_app fun j => (h j).pullback c hc
  }
  exact (a.post lim).transport (limitIsoFlipCompLim X).symm

lemma Subdivision.prod [HasZeroMorphisms C] [HasBinaryProducts C]
    {X Y : Subtype p ⥤ C} (hX : Subdivision X) (hY : Subdivision Y) :
    Subdivision (X ⨯ Y) := by
  apply Subdivision.limit
  rintro ⟨⟨⟩⟩
  · exact hX
  · exact hY

lemma Subdivision.pi [HasZeroMorphisms C] {I : Type*} [HasProductsOfShape I C]
    {X : I → Subtype p ⥤ C} (h : ∀ i, Subdivision (X i)) :
    Subdivision (∏ᶜ X) :=
  Subdivision.limit _ fun i => h i.as

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
