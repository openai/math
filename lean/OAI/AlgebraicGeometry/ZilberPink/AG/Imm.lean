module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Morph
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots

/-!
# Immersions

More generally `MorphWith P f` for a property of scheme morphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  {f : X → Y} {g : Y → Z}

lemma points_regAt_comp_iff {k} {M : Type*} [TopologicalSpace M] [Plots M]
    {m : M} {x : M → X} :
    RegAt k (fun z => points X (x z)) m ↔ RegAt k x m :=
  ⟨fun h => ((regAt_points_symm _).comp h).congr
    (.of_forall fun _ => (points X).symm_apply_apply _), fun h => (regAt_points _).comp h⟩

/-- Morphism with additional property. -/
def MorphWith (P : MorphismProperty Scheme.{0}) (f : X → Y) : Prop :=
  ∃ a : model X ⟶ model Y, f = onPts a ∧ P a.hom

namespace MorphWith
variable {P : MorphismProperty Scheme.{0}}

lemma morph (h : MorphWith P f) : Morph f := by
  obtain ⟨a,rfl,_⟩ := h
  exact morph_onPts _

lemma prop (h : MorphWith P f) : P h.morph.arrow.hom := by
  obtain ⟨a,e,ha⟩ := (id h)
  rwa [h.morph.arrow_eq a ((eq_onPts_iff _).mp e)]

lemma mk (a : model X ⟶ model Y)
    (he : ∀ x, a.pt (points X x) = points Y (f x)) (hp : P a.hom) :
    MorphWith P f :=
  ⟨a, (eq_onPts_iff _).mpr he, hp⟩

lemma of_morph (hf : Morph f) (hp : P hf.arrow.hom) : MorphWith P f :=
  ⟨hf.arrow, hf.onPts_arrow.symm, hp⟩

lemma id [P.ContainsIdentities] : MorphWith P (fun x : X => x) :=
  mk (𝟙 _) (fun _ => SFT.pt_id _) (P.id_mem _)

lemma comp [P.IsStableUnderComposition] (hg : MorphWith P g) (hf : MorphWith P f) :
    MorphWith P (fun x => g (f x)) :=
  of_morph (hg.morph.comp hf.morph) (by
    rw [hg.morph.arrow_comp hf.morph, SFT.comp_hom]
    exact P.comp_mem _ _ hf.prop hg.prop)

lemma congr (hf : MorphWith P f) {f' : X → Y} (he : ∀ x, f x = f' x) : MorphWith P f' :=
  funext he ▸ hf

end MorphWith

namespace Imm

lemma iff : Imm f ↔ MorphWith @IsImmersion f := Iff.rfl
lemma morph (h : Imm f) : Morph f := (iff.mp h).morph
lemma prop (h : Imm f) : IsImmersion h.morph.arrow.hom := (iff.mp h).prop

lemma mk (a : model X ⟶ model Y) (he : ∀ x, a.pt (points X x) = points Y (f x))
    (hp : IsImmersion a.hom) : Imm f :=
  iff.mpr (.mk a he hp)

lemma of_morph (hf : Morph f) (hp : IsImmersion hf.arrow.hom) : Imm f :=
  iff.mpr (.of_morph hf hp)

lemma id : Imm (fun x : X => x) := by
  apply mk (𝟙 _) (fun _ => SFT.pt_id _)
  change IsImmersion (𝟙 (model X).X)
  infer_instance
lemma comp (hg : Imm g) (hf : Imm f) : Imm (fun x => g (f x)) :=
  of_morph (hg.morph.comp hf.morph) (by
    rw [hg.morph.arrow_comp hf.morph, SFT.comp_hom]
    have := hf.prop
    have := hg.prop
    infer_instance)
lemma congr (hf : Imm f) {f' : X → Y} (he : ∀ x, f x = f' x) : Imm f' :=
  funext he ▸ hf

lemma of_comp (hg : Morph g) (hf : Morph f) (h : Imm (fun x => g (f x))) : Imm f := by
  have := h.prop
  rw [hg.arrow_comp hf, SFT.comp_hom] at this
  exact of_morph hf (IsImmersion.of_comp _ hg.arrow.hom)

lemma isEmbedding (h : Imm f) : IsEmbedding f := by
  obtain ⟨a,rfl,ha⟩ := h
  exact (pointsHomeo Y).symm.isEmbedding.comp
    ((a.isEmbedding_pt _).comp (pointsHomeo X).isEmbedding)

lemma injective (h : Imm f) : Function.Injective f := h.isEmbedding.injective

lemma regAt_comp_iff {k} {M : Type*} [TopologicalSpace M] [Plots M]
    {m : M} {x : M → X} (h : Imm f) :
    RegAt k (fun z => f (x z)) m ↔ RegAt k x m := by
  have := h.prop
  rw [← points_regAt_comp_iff (X := Y), ← points_regAt_comp_iff (X := X) (x := x)]
  simp_rw [← h.morph.arrow_points]
  exact h.morph.arrow.regAt_pt_comp_iff

end Imm

abbrev OpenImm (f : X → Y) : Prop := MorphWith @IsOpenImmersion f

lemma OpenImm.imm (h : OpenImm f) : Imm f := by
  apply Imm.of_morph h.morph
  have := h.prop
  infer_instance

lemma OpenImm.isOpenEmbedding (h : OpenImm f) : IsOpenEmbedding f := by
  obtain ⟨a,rfl,ha⟩ := h
  exact (pointsHomeo Y).symm.isOpenEmbedding.comp
    ((a.isOpenEmbedding_pt _).comp (pointsHomeo X).isOpenEmbedding)

abbrev ClosedImm (f : X → Y) : Prop := MorphWith @IsClosedImmersion f

lemma ClosedImm.imm (h : ClosedImm f) : Imm f := by
  apply Imm.of_morph h.morph
  have := h.prop
  infer_instance

lemma ClosedImm.isClosedEmbedding (h : ClosedImm f) : IsClosedEmbedding f := by
  obtain ⟨a,rfl,ha⟩ := h
  exact (pointsHomeo Y).symm.isClosedEmbedding.comp
    ((a.isClosedEmbedding_pt _).comp (pointsHomeo X).isClosedEmbedding)

end OAI.AlgebraicGeometry.ZilberPink.AG
