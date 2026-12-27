module

public import Mathlib.CategoryTheory.Abelian.Subobject

/-!
# A single choice of joins/meets on subobjects

Mathlib's constructions `Subobject.completeSemilatticeSup`,
`Subobject.completeSemilatticeInf` (and its CompleteLattice instance)
use an extra universe parameter from wellpoweredness. Thus different
choices of universe can lead to diamond issues, even before extending
use to categories that have complete subobject lattices for other reasons.

For coherent handling across the project, this file gives the Prop class
`SubobjectComplete` that says all joins (hence meets) exist. We give it from
Mathlib wellpoweredness and completeness or cocompleteness at the
morphism universe. Whenever working with abelian categories and arbitrary
joins/meets of subobjects **please import this module and make sure this
Prop class synthesizes**. It provides a canonical choice of operations used
throughout, with priority above the universe-dependent ones.

When interfacing to library results explicitly about these operations on
subobjects, remember that the operations are only propositionally equal by
uniqueness; use the `iSup_eq_mathlib` etc. lemmas when needed.
-/

@[expose] public section

noncomputable section

universe w v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

/-- Existence of all joins in each subobject lattice. -/
class SubobjectComplete (C : Type u) [Category.{v} C] : Prop where
  exists_isLUB {X : C} (s : Set (Subobject X)) : ∃ t, IsLUB s t

namespace SubobjectComplete

variable {C : Type u} [Category.{v} C]

theorem of_exists_isGLB
    (h : ∀ {X : C} (s : Set (Subobject X)), ∃ t, IsGLB s t) :
    SubobjectComplete C where
  exists_isLUB s := h (upperBounds s) |>.imp fun _ ht =>
    ⟨fun _ hx => ht.2 (fun _ hy => hy hx), ht.1⟩

variable (C)

theorem of_hasLimits [LocallySmall.{w} C] [WellPowered.{w} C] [HasLimitsOfSize.{w,w} C] :
    SubobjectComplete C :=
  of_exists_isGLB fun s => ⟨_, @isGLB_sInf _ (Subobject.completeSemilatticeInf.{w}) s⟩

theorem of_hasColimits [LocallySmall.{w} C] [WellPowered.{w} C] [HasColimitsOfSize.{w,w} C]
    [HasImages C] : SubobjectComplete C where
  exists_isLUB s := ⟨_, @isLUB_sSup _ (Subobject.completeSemilatticeSup.{w}) s⟩

instance (priority := 50) [WellPowered.{v} C] [HasLimits C] : SubobjectComplete C :=
  of_hasLimits.{v} C

instance (priority := 50) [WellPowered.{v} C] [HasColimits C] [HasImages C] :
    SubobjectComplete C :=
  of_hasColimits.{v} C

variable {C} [SubobjectComplete C] {X : C}

lemma exists_isGLB (s : Set (Subobject X)) : ∃ t, IsGLB s t :=
  exists_isLUB (lowerBounds s) |>.imp fun _ ht => ⟨fun _ hx => ht.2 (fun _ hy => hy hx), ht.1⟩

instance (priority := 2000) supSet [Abelian C] : SupSet (Subobject X) where
  sSup s := (exists_isLUB s).choose

instance (priority := 2000) infSet [Abelian C] : InfSet (Subobject X) where
  sInf s := (exists_isGLB s).choose

instance (priority := 2000) completeSemilatticeSup [Abelian C] : CompleteSemilatticeSup (Subobject X) where
  toSupSet := supSet
  isLUB_sSup s := (exists_isLUB s).choose_spec

instance (priority := 2000) completeSemilatticeInf [Abelian C] : CompleteSemilatticeInf (Subobject X) where
  toInfSet := infSet
  isGLB_sInf s := (exists_isGLB s).choose_spec

instance (priority := 2000) completeLattice [Abelian C] : CompleteLattice (Subobject X) :=
  { completeSemilatticeInf, completeSemilatticeSup,
    (inferInstance : Lattice (Subobject X)), (inferInstance : BoundedOrder (Subobject X)) with }

variable [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]

lemma sSup_eq_mathlib [HasCoproducts.{w} C] (s : Set (Subobject X)) :
    sSup s = Subobject.sSup.{w} s :=
  (isLUB_sSup s).unique (@isLUB_sSup _ (Subobject.completeSemilatticeSup.{w}) s)

lemma sInf_eq_mathlib [HasWidePullbacks.{w} C] (s : Set (Subobject X)) :
    sInf s = Subobject.sInf.{w} s :=
  (isGLB_sInf s).unique (@isGLB_sInf _ (Subobject.completeSemilatticeInf.{w}) s)

lemma iSup_eq_mathlib [HasCoproducts.{w} C] {ι : Sort*} (s : ι → Subobject X) :
    ⨆ i, s i = @iSup _ _ (Subobject.completeSemilatticeSup.{w}).toSupSet s :=
  sSup_eq_mathlib.{w} _

lemma iInf_eq_mathlib [HasWidePullbacks.{w} C] {ι : Sort*} (s : ι → Subobject X) :
    ⨅ i, s i = @iInf _ _ (Subobject.completeSemilatticeInf.{w}).toInfSet s :=
  sInf_eq_mathlib.{w} _

end SubobjectComplete

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
