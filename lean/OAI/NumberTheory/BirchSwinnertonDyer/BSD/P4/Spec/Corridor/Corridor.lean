module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sound.Drum

/-!
# Passing heat to coordinates

Splitting finite windows and reading jet prefixes. On pushing,
`(take c k l t).map = take (push c) k l t` by definition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Depth DSeq
namespace BSD.P4.Spec.Corridor
open Wide Band

universe v u
variable {C : Type u} [Category.{v} C]
section
variable [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X : Band C} (c : X.Coords) (k l t t' : ℤ)

abbrev take : X.B k l ⟶ X.LA.obj t := c.incl k l t ()
abbrev put : X.LA.obj t ⟶ X.B k l := c.proj k l () t

lemma window (ht : t ∈ Set.Ico k l) :
    put c k l t ≫ take c k l t' = Mat.id X.LA t' t := by
  rw [put,take,← comp_core_apply,c.proj_incl,mask_apply _ _ _ ht]

lemma split {I : Type*} [Fintype I] {A : C}
    {f : I → (A ⟶ X.B k l)} {g : I → (X.B k l ⟶ A)}
    (h : ∑ i, g i ≫ f i = 𝟙 _) (ht : t ∈ Set.Ico k l) :
    ∑ i, (put c k l t ≫ g i) ≫ (f i ≫ take c k l t') = Mat.id X.LA t' t := by
  simp_rw [Category.assoc, ← Preadditive.comp_sum, ← Category.assoc (g _),
    ← Preadditive.sum_comp]
  rw [h,Category.id_comp,window _ _ _ _ _ ht]

end

open Limits BSD.SharedCat Sound
open scoped ERankMetric

variable [Abelian C] [LengthInf C] [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
  [AB5OfSize.{0,0} C] [SubobjectComplete C] [LengthInf.Continuous C]
  {X : Band C} (c : X.Coords) (k l t : ℤ)

/-- Prefix of a jet, between k and l, read literally. -/
lemma prefixSlot (ht : t ∈ Set.Ico k l) {A : C} (u : A ⟶ X.J k) :
    u ≫ X.jetι k ≫ (la c).inv ≫ outPin X.LA t =
      u ≫ X.jetπ k l ≫ take c k l t := by
  rw [← Local.ofJet_toLaurent_assoc, ← col_la_assoc c, Iso.hom_inv_id_assoc,
    beat_pin]
  have h := ent_congr (c.col_proj_assoc (Local.ofJet_depth u) l (c.incl k l)) t ()
  rw [c.proj_incl, comp_mask_apply _ _ _ _ ht, Local.ofJet_app,
    coreMap_comp_apply, Category.assoc] at h
  exact h

/-- Earlier slots see nothing. -/
lemma before (ht : t < k) {A : C} (u : A ⟶ X.J k) :
    u ≫ X.jetι k ≫ (la c).inv ≫ outPin X.LA t = 0 := by
  rw [← Local.ofJet_toLaurent_assoc, ← col_la_assoc c, Iso.hom_inv_id_assoc,
    beat_pin]
  exact not_ne_iff.mp fun h => ht.not_ge (c.col_allows.mpr (Local.ofJet_depth u) h le_rfl)

end BSD.P4.Spec.Corridor

end OAI.NumberTheory.BirchSwinnertonDyer
