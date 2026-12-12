import OAI.CategoryTheory.DG.DGCat.Pushouts
import OAI.CategoryTheory.DG.ModuleLocalization

/-!
We verify the localization hypotheses for DK and Morita weak equivalences.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

open Limits _root_.OAI.CategoryTheory.DG.DGCat

variable {A B : DG.DGCat}

private theorem surj {f : A ⟶ B} (h : trivialFib DG.DGCat f) (i j) :
    Function.Surjective (f.map i j) :=
  (Chains.epi_iff _).mp ((Chains.trivialFib_iff _).mp (h.2 i j)).1

private theorem coproduct [Relative DG.DGCat]
    [MorphismProperty.IsStableUnderCoproducts.{0} (equivs DG.DGCat)]
    {f : A ⟶ B} (h : WeakEq f) (Z : DG.DGCat) :
    WeakEq (coprod.map f (𝟙 Z)) := by
  unfold coprod.map WeakEq
  apply MorphismProperty.colimMap
  rintro ⟨_ | _⟩
  · exact h
  · exact WeakEq.id Z

instance moritaLocalization : HasDGLocalization where
  quasi h := h.1
  surj := surj
  coprod := coproduct
  trivial c := c.localizesModules.weakEq_of_trivial

attribute [local instance] DGCat.relativeDK

instance dkLocalization : HasDGLocalization where
  quasi h := h.1
  surj := surj
  coprod := coproduct
  trivial c i := by
    refine ⟨(c.localizesModules.weakEq_of_trivial i).1, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := c.bijective.2 y
    exact ⟨x, Morita.BundledCategory.Isomorphic.refl _ _⟩

end

end OAI.CategoryTheory.DG
