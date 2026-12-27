module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe v u

/-- An abelian enlargement by pro-limits with no new subobjects. -/
structure ProCompletion (C : Type u) [Category.{v} C] [Abelian C] where
  D : Type (max u v + 1)
  [cat : Category.{max u v} D]
  [ab : Abelian D]
  [limits : HasLimits D]
  [exactLimits : AB5Star D]
  [wellPowered : WellPowered.{max u v} D]
  i : C ⥤ D
  [full : i.Full]
  [faithful : i.Faithful]
  [leftExact : PreservesFiniteLimits i]
  [rightExact : PreservesFiniteColimits i]
  subIso (X : C) : Subobject X ≃o Subobject (i.obj X)
  subIso_apply (X : C) (S : Subobject X) : subIso X S = S.fmap i
  presentation (X : D) :
    ∃ (I : Type (max u v)) (_ : SmallCategory I) (_ : IsCofiltered I) (F : I ⥤ C),
      Nonempty (X ≅ limit (F ⋙ i))

namespace ProCompletion

attribute [instance] cat ab limits exactLimits wellPowered full faithful leftExact rightExact
attribute [simp] subIso_apply

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ProCompletion C)

instance : P.i.Additive := Functor.additive_of_preserves_binary_products _

theorem surjective_fmap (X : C) :
    Function.Surjective (fun S : Subobject X => S.fmap P.i) := by
  simpa [Function.Surjective] using (P.subIso X).surjective

section

variable [SubobjectComplete C]
    {X : C} {ι : Sort*}

theorem fmap_iSup (S : ι → Subobject X) :
    (⨆ i, S i).fmap P.i = ⨆ i, (S i).fmap P.i := by
  simpa using (P.subIso X).map_iSup S

theorem fmap_iInf (S : ι → Subobject X) :
    (⨅ i, S i).fmap P.i = ⨅ i, (S i).fmap P.i := by
  simpa using (P.subIso X).map_iInf S

end

end ProCompletion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
