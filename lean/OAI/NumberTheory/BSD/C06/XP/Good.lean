module

public import OAI.NumberTheory.BSD.C06.XP.BoxOK
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.XP.Split

/-!
# Good widths for external products

If factors are good at given widths then their sum is good for the product.
So too with good-on-positive-definite factors, by a diagonal criterion.
No flatness hypotheses on values are needed.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem
public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

variable [XPAPI] [XPStageAPI] [stage.GradeAPI]

open scoped ComplexOrder

namespace XP

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, LexMod (widthChart E (s i)) C}
variable {G : LexMod (widthChart E t) C}
variable (x : IsBox F G) (h : FParts s t)
include x h

theorem isAcyclic_grid {D : ι → Set Width}
    (hD : ∀ i, IsGrid (s i) (D i))
    (ha : ∀ i, ∀ w ∈ D i, (F i).IsAcyclic w)
    {W : ι → Width} (hw : ∀ i, W i ∈ D i) :
    G.IsAcyclic (∑ i, W i) := by
  refine Acyclic.iso ?_ (splitFrame E h W _ (fun i => (hD i).valid (hw i)) rfl).iso.symm
  exact x.acyclic (h.combine_good E Kalg true)
    (fun i => (hD i).stable_tagLine E) (fun i => fun w => ha i _ w.property) (fun i => ⟨_,hw i⟩)

theorem isAcyclic {W : ι → Width} (ha : ∀ i, (F i).Good (W i)) :
    G.IsAcyclic (∑ i, W i) :=
  x.isAcyclic_grid h (fun i => (ha i).hasGood.isGrid) (fun _ => fun _ => Good.isAcyclic) ha

theorem good {W : ι → Width} (ha : ∀ i, (F i).Good (W i)) :
    G.Good (∑ i, W i) where
  valid := h.sumGoodWidthIn (fun i => (ha i).valid)
  acyclic_add {U} hu := by
    have hU (i) := hu.restrict (s i)
    rw [← h.sum_restrict_diag hu.2 (fun _ _ => hu.off), ← Finset.sum_add_distrib]
    exact x.isAcyclic h (fun i => (ha i).add_diag (hU i))

theorem hasGood (ha : ∀ i, (F i).HasGood) : G.HasGood := by
  choose W hw using ha
  exact (x.good h hw).hasGood

theorem goodPD [LexSiteAPI] [stage.PDDAPI] (ha : ∀ i, (F i).GoodPD) : G.GoodPD := by
  refine G.goodPD_of_diagonal fun W hw hp => ?_
  rw [← h.sum_restrict_diag hw.2 (fun _ _ => hw.off)]
  exact x.isAcyclic h (fun i => ha i _ (hw.restrict _).valid (hp.restrict (h.sub i)))

end XP

namespace XP₂

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ : LexMod (widthChart E s₁) C} {F₂ : LexMod (widthChart E s₂) C}
variable {G : LexMod (widthChart E t) C}
variable (x : IsBox₂ F₁ F₂ G) (h : FParts₂ s₁ s₂ t)
include x h

theorem isAcyclic_grid {D₁ : Set Width} {D₂ : Set Width}
    (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂)
    (ha₁ : ∀ w ∈ D₁, F₁.IsAcyclic w) (ha₂ : ∀ w ∈ D₂, F₂.IsAcyclic w)
    {W₁ : Width} {W₂ : Width} (hw₁ : W₁ ∈ D₁) (hw₂ : W₂ ∈ D₂) :
    G.IsAcyclic (W₁ + W₂) := by
  refine Acyclic.iso ?_ (splitFrame E h W₁ W₂ _ (hD₁.valid hw₁) (hD₂.valid hw₂) rfl).iso.symm
  exact x.acyclic (h.combine_good E Kalg true)
    (hD₁.stable_tagLine E) (hD₂.stable_tagLine E) (fun w => ha₁ _ w.property) (fun w => ha₂ _ w.property)
    ⟨_,hw₁⟩ ⟨_,hw₂⟩

theorem isAcyclic {W₁ : Width} {W₂ : Width} (ha₁ : F₁.Good W₁) (ha₂ : F₂.Good W₂) :
    G.IsAcyclic (W₁ + W₂) :=
  x.isAcyclic_grid h (ha₁.hasGood.isGrid) (ha₂.hasGood.isGrid)
    (fun _ => Good.isAcyclic) (fun _ => Good.isAcyclic) ha₁ ha₂

theorem good {W₁ : Width} {W₂ : Width} (ha₁ : F₁.Good W₁) (ha₂ : F₂.Good W₂) :
    G.Good (W₁ + W₂) where
  valid := h.addGoodWidthIn (ha₁.valid) (ha₂.valid)
  acyclic_add {U} hu := by
    rw [← h.add_restrict_diag hu.2 (fun _ _ => hu.off), add_add_add_comm]
    exact x.isAcyclic h (ha₁.add_diag (hu.restrict _)) (ha₂.add_diag (hu.restrict _))

theorem hasGood (ha₁ : F₁.HasGood) (ha₂ : F₂.HasGood) : G.HasGood := by
  obtain ⟨W₁,hw₁⟩ := ha₁
  obtain ⟨W₂,hw₂⟩ := ha₂
  exact (x.good h hw₁ hw₂).hasGood

theorem goodPD [LexSiteAPI] [stage.PDDAPI] (ha₁ : F₁.GoodPD) (ha₂ : F₂.GoodPD) : G.GoodPD := by
  refine G.goodPD_of_diagonal fun W hw hp => ?_
  rw [← h.add_restrict_diag hw.2 (fun _ _ => hw.off)]
  exact x.isAcyclic h (ha₁ _ (hw.restrict _).valid (hp.restrict h.left))
    (ha₂ _ (hw.restrict _).valid (hp.restrict h.right))

end XP₂
end OAI.NumberTheory.BSD.LexMod
