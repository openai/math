module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Normalize
public import OAI.AlgebraicGeometry.ZilberPink.AG.Prod
import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd
import OAI.AlgebraicGeometry.ZilberPink.AG.AnTopology
import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity
import OAI.AlgebraicGeometry.ZilberPink.AG.QSubtype
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Descend a normal variety using correspondences
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y : Type} [Var X] [Var Y] {S : Set X} {f : X → Y}

/-- For each point x and nonempty open U there is a correspondence on X
with proper second projection and dense S-pairs, taking x somewhere into U. -/
def CorrDense (S : Set X) : Prop :=
  ∀ (x : X) (U : Set X), ZO U → U.Nonempty →
    ∃ R : Set (X × X), IsProperMap (fun p : R => p.val.2) ∧
      zcl (R ∩ S ×ˢ S) = R ∧ ∃ y ∈ U, (x,y) ∈ R

private lemma proper_image {R : Set (X × X)} (hr : ZK R)
    (hp : IsProperMap (fun p : R => p.val.2)) (hf : Morph f) :
    ZC (Prod.map f _root_.id '' R) := by
  have m := hf.prodMap (Morph.id (X := X))
  apply (hr.image m).zc
  rw [← range_domRestrict]
  exact (isProperMap_of_comp_of_t2 (m.continuous.comp continuous_subtype_val) continuous_snd hp).isClosedMap.isClosed_range

variable [QForm Y]

private lemma closure_defined (hf : Morph f) (h : ∀ x ∈ S, QPt (f x)) :
    Defined (zcl (f '' zcl S)) := by
  rw [zcl_image_zcl hf]
  apply Defined.zcl
  rintro σ _ ⟨x,hx,rfl⟩
  rw [h x hx σ]
  exact mem_image_of_mem _ hx

lemma OpenImm.defined_of_corrDense (hf : OpenImm f) (hc : CorrDense S)
    (hne : S.Nonempty) (h : ∀ x ∈ S, QPt (f x)) :
    Defined (range f) := by
  rintro σ _ ⟨x,rfl⟩
  have o : ZO (qconj σ ⁻¹' range f) := by
    let := zar Y
    exact IsOpen.preimage (zcontinuous_qconj σ) hf.zo_range
  obtain ⟨w,hw⟩ := hne
  obtain ⟨R,hp,e,y,⟨z,hz⟩,hxy⟩ := hc x _ (o.preimage hf.morph)
    ⟨w,w,(h _ hw σ).symm⟩
  have defd := closure_defined (S := R ∩ S ×ˢ S) (hf.morph.prodMap hf.morph)
    (fun _ hx => qpt_prod_iff.mpr ⟨h _ hx.2.1,h _ hx.2.2⟩)
  rw [e] at defd
  have m := defd σ (subset_zcl (mem_image_of_mem _ hxy))
  have r : ZK R := by rw [← e]; exact zc_zcl.zk
  have im : Imm (Prod.map (@_root_.id Y) f) := Imm.id.prodMap hf.imm
  have eq := im.preimage_zcl_image (Prod.map f _root_.id '' R)
  rw [(proper_image r hp hf.morph).zcl_eq, image_image] at eq
  have sub : (qconj σ (f x), z) ∈ Prod.map f _root_.id '' R := by
    rw [← eq, mem_preimage, Prod.map_apply, id_eq, hz, ← qconj_prodMk]
    exact m
  obtain ⟨p,-,e'⟩ := sub
  exact ⟨p.1, congrArg Prod.fst e'⟩

private lemma qpt_finite [QForm X] (hf : QMorph f) (hfin : MorphWith @IsFinite f)
    (x : X) (hx : QPt (f x)) : QPt x := by
  have := hfin.prop
  refine qpt_of_countable (zc_singleton.preimage hf.morph).zk
    ((defined_singleton.mpr hx).preimage hf) ?_ rfl
  apply ((hf.morph.arrow.hom.finite_preimage_singleton (supp (f x))).countable.preimage
    supp_injective).mono
  intro w ew
  change f w = f x at ew
  rw [mem_preimage, mem_preimage, Morph.hom_supp, ew]
  rfl

/-- Descent criterion by correspondences. -/
theorem Morph.exists_qform_of_corrDense (hf : Morph f) (hi : Function.Injective f)
    (hir : ZI (univ : Set X)) (hn : NormalVar X)
    (hc : CorrDense S) (hd : zcl S = univ) (h : ∀ x ∈ S, QPt (f x)) :
    ∃ _ : QForm X, QMorph f ∧ ∀ x ∈ S, QPt x := by
  have ne : S.Nonempty := (zi_zcl.mp (hd.symm ▸ hir)).nonempty
  let T := zcl (range f)
  have : Fact (ZLC T) := ⟨zc_zcl.zlc⟩
  have : Fact (Defined T) := ⟨by simpa only [hd, image_univ] using closure_defined hf h⟩
  let a (x : X) : T := ⟨f x,subset_zcl (mem_range_self _)⟩
  have ma : Morph a := hf.subtype_mk _
  obtain ⟨N,_,_,q,g,-,-,hq,fin,op,-,e⟩ := ma.factor_normal
    (fun _ _ he => hi (congrArg Subtype.val he)) (by
      rw [← imm_val.preimage_zcl_image, ← range_comp]
      exact eq_univ_of_forall fun x : T => x.property) hir hn
  have hg (x) (hx : x ∈ S) : QPt (g x) := qpt_finite hq fin _ (by
    rw [show q (g x) = a x from congrFun e x, qpt_subtype]
    exact h _ hx)
  obtain ⟨_,qg⟩ := op.imm.exists_qform (op.defined_of_corrDense hc ne hg)
  exact ⟨_, qmorph_val.comp (show QMorph a by rw [← e]; exact hq.comp qg),
    fun x hx σ => op.imm.injective (by rw [← qg.qconj_apply, hg x hx])⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
