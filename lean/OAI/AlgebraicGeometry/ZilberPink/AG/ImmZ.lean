module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Imm
public import OAI.AlgebraicGeometry.ZilberPink.AG.Support
import OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.LocallyClosed

/-!
# More on immersions

Following `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Subtype`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  {f : X → Y} {g : Y → Z}

attribute [local instance high] zar

namespace Imm

lemma zIsEmbedding (hf : Imm f) : IsEmbedding f := by
  have := hf.prop
  apply IsEmbedding.of_comp hf.morph.zcontinuous supp_isEmbedding.continuous
  have e : supp ∘ f = hf.morph.arrow.hom ∘ supp := funext fun x => (hf.morph.hom_supp _).symm
  rw [e]
  exact hf.morph.arrow.hom.isEmbedding.comp supp_isEmbedding

lemma zi_image_iff (hf : Imm f) {s : Set X} : ZI (f '' s) ↔ ZI s :=
  irreducible_image_iff hf.zIsEmbedding.isInducing

lemma preimage_zcl_image (hf : Imm f) (s : Set X) : f ⁻¹' zcl (f '' s) = zcl s :=
  (hf.zIsEmbedding.isInducing.closure_eq_preimage_closure_image _).symm

lemma zlc_range (hf : Imm f) : ZLC (range f) := by
  rw [← hf.morph.zk_range.preimage_sch, sch_range hf.morph]
  have := hf.prop
  exact hf.morph.arrow.hom.isLocallyClosed_range.preimage supp_isEmbedding.continuous

lemma openImm (hf : Imm f) (hr : ZO (range f)) : OpenImm f := by
  have := hf.prop
  apply MorphWith.of_morph hf.morph
  apply OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.openImmersion_of_isOpen_range
  rw [← sch_range hf.morph]
  exact hr.sch_open

lemma closedImm (hf : Imm f) (hr : ZC (range f)) : ClosedImm f := by
  have := hf.prop
  apply MorphWith.of_morph hf.morph
  refine ⟨⟨hf.morph.arrow.hom.isEmbedding, ?_⟩⟩
  rw [← sch_range hf.morph]
  exact hr.sch_closed

lemma morph_of_comp (hg : Imm g) (h : Morph (fun x => g (f x))) : Morph f := by
  have := hg.prop
  obtain ⟨a,ha⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.lift_of_range_subset h.arrow.hom hg.morph.arrow.hom (by
    rw [← sch_range h, ← sch_range hg.morph,
      sch_subset_sch h.zk_range hg.morph.zk_range]
    rintro _ ⟨x,rfl⟩; exact mem_range_self _)
  let b : model X ⟶ model Y := ⟨a, by
    rw [← hg.morph.arrow.over, ← Category.assoc, ha, h.arrow.over]⟩
  have hb : b ≫ hg.morph.arrow = h.arrow := SFT.Hom.ext ha
  refine ⟨b, funext fun x => hg.injective ?_⟩
  simpa only [onPts_comp, hg.morph.onPts_arrow, h.onPts_arrow] using
    congrArg (fun a => onPts a x) hb.symm

lemma morph_comp_iff (hg : Imm g) : Morph (fun x => g (f x)) ↔ Morph f :=
  ⟨hg.morph_of_comp,hg.morph.comp⟩

lemma comp_iff (hg : Imm g) : Imm (fun x => g (f x)) ↔ Imm f :=
  ⟨fun h => of_comp hg.morph (hg.morph_of_comp h.morph) h,hg.comp⟩

end Imm

lemma OpenImm.zo_range (hf : OpenImm f) : ZO (range f) := by
  have := hf.prop
  rw [← hf.morph.zk_range.preimage_sch, sch_range hf.morph]
  exact hf.morph.arrow.hom.isOpenEmbedding.isOpen_range.preimage supp_isEmbedding.continuous

lemma OpenImm.zIsOpenEmbedding (hf : OpenImm f) : IsOpenEmbedding f :=
  ⟨hf.imm.zIsEmbedding, hf.zo_range⟩

lemma ZO.image {s : Set X} (hs : ZO s) (hf : OpenImm f) : ZO (f '' s) :=
  hf.zIsOpenEmbedding.isOpenMap s hs

lemma ClosedImm.zc_range (hf : ClosedImm f) : ZC (range f) := by
  have := hf.prop
  rw [← hf.morph.zk_range.preimage_sch, sch_range hf.morph]
  exact hf.morph.arrow.hom.isClosedEmbedding.isClosed_range.preimage supp_isEmbedding.continuous

lemma ClosedImm.zIsClosedEmbedding (hf : ClosedImm f) : IsClosedEmbedding f :=
  ⟨hf.imm.zIsEmbedding, hf.zc_range⟩

lemma ZC.image {s : Set X} (hs : ZC s) (hf : ClosedImm f) : ZC (f '' s) :=
  hf.zIsClosedEmbedding.isClosedMap s hs

end OAI.AlgebraicGeometry.ZilberPink.AG
