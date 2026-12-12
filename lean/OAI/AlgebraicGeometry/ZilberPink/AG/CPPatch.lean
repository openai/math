module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPChart
import OAI.AlgebraicGeometry.ZilberPink.AG.CPSlice

/-!
# Induced patch embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {I : Type} [Finite I]
variable {X : Type} [Var X]

/-- Restrict to the preimage of a patch and use normalized representatives. -/
def patchMap (f : X → CP I) (i : I) : f ⁻¹' patch i → I → ℂ :=
  fun x => patchNorm i ⟨f x,x.property⟩

variable {f : X → CP I} {i : I} {s : Set X}

omit [Var X] [Finite I] in
lemma patchMap_apply (x : f ⁻¹' patch i) : patchMap f i x = normVec i (f x) := rfl

omit [Var X] [Finite I] in
lemma patchMap_image (f : X → CP I) (s : Set X) :
    patchMap f i '' (Subtype.val ⁻¹' s) = slice i (f '' s) := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h : InChart (f x.val) i := x.property
    exact ⟨⟨_,⟨_,hx,rfl⟩,h.rep⟩,h.normVec_self⟩
  · rintro ⟨⟨_,⟨x,hx,rfl⟩,h⟩,k⟩
    exact ⟨⟨x,(normVec_eq h k).1⟩,hx,(normVec_eq h k).2⟩

lemma Morph.zo_patch (hf : Morph f) (i : I) : ZO (f ⁻¹' patch i) :=
  (zo_inChart i).preimage hf

lemma QMorph.defined_patch [QForm X] (hf : QMorph f) (i : I) : Defined (f ⁻¹' patch i) :=
  (defined_inChart i).preimage hf

variable [Fact (ZLC (f ⁻¹' patch i))]

lemma Morph.patchMap (hf : Morph f) : Morph (patchMap f i) :=
  (qmorph_patchNorm i).morph.comp ((hf.comp morph_val).subtype_mk (fun x => x.property))

lemma QMorph.patchMap [QForm X] [Fact (Defined (f ⁻¹' patch i))]
    (hf : QMorph f) : QMorph (patchMap f i) :=
  (qmorph_patchNorm i).comp ((hf.comp qmorph_val).subtype_mk (fun x => x.property))

lemma Imm.patchMap (hf : Imm f) : Imm (patchMap f i) := by
  let g (x : f ⁻¹' patch i) : patch i := ⟨f x,x.property⟩
  have hg : Imm g := imm_val.comp_iff.mp (hf.comp imm_val)
  exact (closedImm_patchNorm i).imm.comp hg

lemma ClosedImm.patchMap (hf : ClosedImm f) : ClosedImm (patchMap f i) := by
  apply hf.imm.patchMap.closedImm
  rw [← image_univ, ← preimage_univ (f := Subtype.val),patchMap_image,image_univ]
  exact hf.zc_range.slice i

end OAI.AlgebraicGeometry.ZilberPink.AG
