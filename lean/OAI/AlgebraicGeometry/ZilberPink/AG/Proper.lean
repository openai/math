module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Projective
public import OAI.AlgebraicGeometry.ZilberPink.AG.StructureProp
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology
import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity

/-!
# Proper maps
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]

abbrev ProperMorph (f : X → Y) : Prop := MorphWith @IsProper f

variable {f : X → Y}

lemma ProperMorph.isProperMap (hf : ProperMorph f) : IsProperMap f := by
  obtain ⟨a,rfl,h⟩ := hf
  exact (pointsHomeo Y).symm.isProperMap.comp
    ((a.hom.isProperMap_an a.over).comp (pointsHomeo X).isProperMap)

lemma Morph.properMorph (hf : Morph f) (h : IsProper (model X).π) : ProperMorph f := by
  apply MorphWith.of_morph hf
  have : IsProper (hf.arrow.hom ≫ (model Y).π) := by rwa [hf.arrow.over]
  exact IsProper.of_comp _ (model Y).π

lemma ClosedImm.properMorph (hf : ClosedImm f) : ProperMorph f :=
  have := hf.prop
  MorphWith.of_morph hf.morph (inferInstanceAs (IsProper _))

lemma properMorph_fst (h : IsProper (model Y).π) :
    ProperMorph (Prod.fst : X × Y → X) := morphWith_fst _ h

lemma compactSpace_of_proper (h : IsProper (model X).π) : CompactSpace X := by
  have : CompactSpace (model X).ratPt := (model X).π.compactSpace_an _
  exact (pointsHomeo X).symm.compactSpace

lemma compactSpace_of_projective (h : IsProjective (model X).π) : CompactSpace X :=
  compactSpace_of_proper (IsProjective.isProper _)

lemma ZC.image_of_proper {s : Set X} (hs : ZC s) (hf : ProperMorph f) : ZC (f '' s) :=
  (hs.zk.image hf.morph).zc (hf.isProperMap.isClosedMap _ hs.isClosed)

lemma Imm.closedImm_of_isClosed (hf : Imm f) (h : IsClosed (range f)) : ClosedImm f :=
  hf.closedImm (hf.zlc_range.zk.zc h)

lemma Imm.closedImm_of_compact [CompactSpace X] (hf : Imm f) : ClosedImm f :=
  hf.closedImm_of_isClosed (isCompact_range hf.morph.continuous).isClosed

lemma projective_iff_compact (qp : IsQuasiProjective (model X).π) :
    IsProjective (model X).π ↔ CompactSpace X := by
  obtain ⟨_,_,_,j⟩ := quasiProjective_iff.mp qp
  exact ⟨compactSpace_of_projective,fun _ => j.closedImm_of_compact.projective inferInstance⟩

lemma Imm.closedImm_graph {j : X → Z}
    (hj : Imm j) (hf : Morph f) (hp : IsProperMap f) :
    ClosedImm (fun x => (f x,j x)) := by
  have i : Imm (fun x => (f x,j x)) := .of_comp morph_snd (hf.prodMk hj.morph) hj
  apply i.closedImm_of_isClosed
  exact (isProperMap_of_comp_of_t2 i.morph.continuous continuous_fst hp).isClosedMap.isClosed_range

lemma properMorph_iff (qp : IsQuasiProjective (model X).π) :
    ProperMorph f ↔ Morph f ∧ IsProperMap f := by
  refine ⟨fun h => ⟨h.morph,h.isProperMap⟩,?_⟩
  rintro ⟨hf,hp⟩
  obtain ⟨I,_,_,j⟩ := quasiProjective_iff.mp qp
  exact (properMorph_fst (Y := CP I) inferInstance).comp (j.closedImm_graph hf hp).properMorph

end OAI.AlgebraicGeometry.ZilberPink.AG
