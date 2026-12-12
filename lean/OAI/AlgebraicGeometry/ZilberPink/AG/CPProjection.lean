module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPRep

/-!
# Projection from punctured affine space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

/-- Punctured affine space. -/
def punct (I : Type) : Set (I → ℂ) := {v | v ≠ 0}

variable {I : Type}

/-- Projection. -/
def cpProj (w : punct I) : CP I :=
  ofVec w.val (CP.unimod_iff_ne_zero.mpr w.property)

lemma rep_cpProj (w : punct I) : Rep (cpProj w) w.val := rep_ofVec ..

lemma cpProj_surjective : Function.Surjective (cpProj (I := I)) := by
  intro p
  obtain ⟨v,hv⟩ := exists_rep p
  exact ⟨⟨v, CP.rep_ne_zero hv⟩, (rep_cpProj _).unique hv⟩

lemma repSet_eq (s : Set (CP I)) :
    repSet s = Subtype.val '' (cpProj ⁻¹' s) := by
  ext v
  constructor
  · rintro ⟨p,hp,hv⟩
    exact ⟨⟨v,CP.rep_ne_zero hv⟩,(show cpProj ⟨v,CP.rep_ne_zero hv⟩ ∈ s by rw [(rep_cpProj _).unique hv]; exact hp),rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨cpProj w,hw,rep_cpProj w⟩

lemma mem_repSet {s : Set (CP I)} {p : CP I} {v : I → ℂ} (h : Rep p v) :
    v ∈ repSet s ↔ p ∈ s :=
  ⟨fun ⟨_,hp,hv⟩ => hv.unique h ▸ hp, fun hp => ⟨_,hp,h⟩⟩

lemma repSet_subset_punct (s : Set (CP I)) : repSet s ⊆ punct I :=
  fun _ ⟨_,_,hv⟩ => CP.rep_ne_zero hv

variable [Finite I]

lemma zo_punct : ZO (punct I) := zc_singleton.compl

instance : Fact (ZLC (punct I)) := ⟨zo_punct.zlc⟩

instance : Fact (Defined (punct I)) := ⟨(defined_singleton.mpr (show QPt (0 : I → ℂ) by
  intro σ; ext; simp)).compl⟩

@[fun_prop] lemma qmorph_cpProj : QMorph (cpProj (I := I)) :=
  .of_rep qmorph_val rep_cpProj

@[fun_prop] lemma morph_cpProj : Morph (cpProj (I := I)) := qmorph_cpProj.morph

lemma cpProj_section (w : punct I) :
    ∃ i, ∃ hi : cpProj w ∈ patch i, ∃ f : patch i → punct I, Morph f ∧
      (∀ p, cpProj (f p) = p.val) ∧ f ⟨cpProj w,hi⟩ = w := by
  obtain ⟨i,hi⟩ := exists_inChart (cpProj w)
  obtain ⟨a,e⟩ := hi.rep.exists_unit_smul (rep_cpProj w)
  let v (p : patch i) := a.val • patchNorm i p
  have h (p : patch i) : Rep p.val (v p) := (rep_patchNorm p).unit_smul a
  have hv : Morph v := Morph.pi (fun j =>
    (Morph.const a.val).mul ((qmorph_patchNorm i).morph.apply j))
  exact ⟨i,hi,_,hv.subtype_mk (fun p => CP.rep_ne_zero (h p)),
    fun p => (rep_cpProj _).unique (h p),Subtype.ext e⟩

lemma zlc_rep : ZLC {x : CP I × (I → ℂ) | Rep x.1 x.2} := by
  let g (w : punct I) := (cpProj w,w.val)
  have hg : Imm g := .of_comp morph_snd (by unfold g; fun_prop) imm_val
  have e : range g = {x | Rep x.1 x.2} := by
    ext ⟨p,v⟩
    constructor
    · rintro ⟨w,⟨⟩⟩
      exact rep_cpProj w
    · intro (h : Rep p v)
      exact ⟨⟨v,CP.rep_ne_zero h⟩,Prod.ext ((rep_cpProj _).unique h) rfl⟩
  exact e ▸ hg.zlc_range

lemma defined_rep : Defined {x : CP I × (I → ℂ) | Rep x.1 x.2} := by
  intro σ x hx
  simpa using qconj_rep σ hx

variable {s : Set (CP I)}

lemma Defined.repSet (hs : Defined s) : Defined (repSet s) := by
  rw [repSet_eq]; exact (hs.preimage qmorph_cpProj).image qmorph_val

lemma ZK.repSet (hs : ZK s) : ZK (repSet s) := by
  rw [repSet_eq]; exact (hs.preimage morph_cpProj).image morph_val

lemma ZLC.repSet (hs : ZLC s) : ZLC (repSet s) := by
  rw [repSet_eq]; exact (hs.preimage morph_cpProj).image imm_val

attribute [local instance high] zar

lemma zIsOpenMap_cpProj : IsOpenMap (cpProj (I := I)) := by
  intro u (hu : ZO u)
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨i,hi,f,hf,hk,e⟩ := cpProj_section w
  refine ⟨_,?_,(hu.preimage hf).image (openImm_patch_val i),
    ⟨⟨_,hi⟩,show f _ ∈ u by rwa [e],rfl⟩⟩
  rintro _ ⟨p,hp,rfl⟩; exact ⟨_,hp,hk p⟩

lemma zQuotient_cpProj : IsQuotientMap (cpProj (I := I)) :=
  zIsOpenMap_cpProj.isQuotientMap morph_cpProj.zcontinuous cpProj_surjective

lemma cpProj_preimage_zcl (s : Set (CP I)) : cpProj ⁻¹' zcl s = zcl (cpProj ⁻¹' s) :=
  zIsOpenMap_cpProj.preimage_closure_eq_closure_preimage morph_cpProj.zcontinuous _

lemma repSet_zcl (s : Set (CP I)) : repSet (zcl s) = zcl (repSet s) \ {0} := by
  rw [repSet_eq,cpProj_preimage_zcl,← imm_val.preimage_zcl_image,image_preimage_eq_inter_range,
    ← repSet_eq,Subtype.range_val]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.AG
