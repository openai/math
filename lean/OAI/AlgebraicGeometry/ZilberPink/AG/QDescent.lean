module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QSubtype
public import OAI.AlgebraicGeometry.ZilberPink.AG.Iso
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd

/-!
# Galois descent of maps
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  [qx : QForm X] [QForm Y] [QForm Z] {f : X → Y}

lemma QMorph.isIso_hom (hf : QMorph f) (h : IsoMorph f) : IsIso hf.arrow.hom :=
  hf.arrow_property (MorphismProperty.isomorphisms _) h.prop

lemma QMorph.isIso_arrow (hf : QMorph f) (h : IsoMorph f) : IsIso hf.arrow :=
  have := hf.isIso_hom h
  SFT.isIso_of_hom _

lemma QMorph.inverse (hf : QMorph f) (h : IsoMorph f)
    {g : Y → X} (hg : Function.LeftInverse f g) : QMorph g := by
  have := hf.isIso_arrow h
  refine (qmorph_qonPts (inv hf.arrow)).congr fun y =>
    h.bijective.injective (Eq.trans ?_ (hg y).symm)
  simpa only [qonPts_comp,qonPts_arrow,qonPts_id] using
    congrArg (fun b => qonPts b y) (IsIso.inv_hom_id hf.arrow)

lemma defined_graph_iff : Defined (range (fun x => (x,f x))) ↔
    ∀ σ x, qconj σ (f x) = f (qconj σ x) := by
  constructor
  · intro h σ x
    obtain ⟨y,e⟩ := h σ (mem_range_self x)
    rw [qconj_prodMk,Prod.mk.injEq] at e
    rw [← e.1,e.2]
  · rintro h σ _ ⟨x,rfl⟩
    rw [qconj_prodMk,h]
    exact mem_range_self _

lemma QMorph.defined_graph (h : QMorph f) : Defined (range (fun x => (x,f x))) :=
  defined_graph_iff.mpr h.qconj_apply

lemma qmorph_of_graph (hf : Morph f) (h : Defined (range (fun x => (x,f x)))) : QMorph f := by
  let s := range (fun x => (x,f x))
  have : Fact (Defined s) := ⟨h⟩
  have : Fact (ZLC s) := ⟨hf.closedImm_graph.zc_range.zlc⟩
  let a (p : s) := p.val.1
  let b (x : X) : s := ⟨(x,f x),mem_range_self x⟩
  have qa : QMorph a := qmorph_val.fst
  have hl : Function.LeftInverse b a := by rintro ⟨_,x,rfl⟩; rfl
  have hr : Function.LeftInverse a b := fun _ => rfl
  have ia := IsoMorph.mk qa.morph
    (morph_subtype_iff.mpr hf.closedImm_graph.morph) hl hr
  exact qmorph_val.snd.comp (qa.inverse ia hr)

lemma qmorph_iff : QMorph f ↔ Morph f ∧ ∀ σ x, qconj σ (f x) = f (qconj σ x) :=
  ⟨fun h => ⟨h.morph,h.qconj_apply⟩, fun h => qmorph_of_graph h.1 (defined_graph_iff.mpr h.2)⟩

lemma QMorph.mk (hf : Morph f) (h : ∀ σ x, qconj σ (f x) = f (qconj σ x)) :
    QMorph f := qmorph_iff.mpr ⟨hf,h⟩

lemma qmorph_const {y : Y} (h : QPt y) : QMorph (fun _ : X => y) :=
  .mk (Morph.const _) (fun σ _ => h σ)

lemma QMorph.defined_range (hf : QMorph f) : Defined (range f) := by
  rw [← image_univ]
  exact defined_univ.image hf

lemma qmorph_of_defined_dense {s : Set X} (hf : Morph f) (hs : zcl s = univ)
    (h : Defined ((fun x => (x,f x)) '' s)) : QMorph f := by
  refine qmorph_of_graph hf ?_
  have r := h.zcl
  rwa [← zcl_image_zcl hf.closedImm_graph.morph, hs, image_univ,
    hf.closedImm_graph.zc_range.zcl_eq] at r

lemma qmorph_of_qpt_dense {s : Set X} (hf : Morph f) (hs : zcl s = univ)
    (h : ∀ x ∈ s, QPt x ∧ QPt (f x)) : QMorph f :=
  qmorph_of_defined_dense hf hs (defined_of_qpt (by
    rintro _ ⟨x,hx,rfl⟩; exact qpt_prod_iff.mpr (h x hx)))

lemma Imm.qmorph_comp_iff {g : Y → Z} (ig : Imm g) (hg : QMorph g) :
    QMorph (fun x => g (f x)) ↔ QMorph f :=
  ⟨fun h => .mk (ig.morph_of_comp h.morph) (fun σ x =>
      ig.injective (by rw [← hg.qconj_apply]; exact h.qconj_apply σ x)), hg.comp⟩

lemma qmorph_subtype_iff {s : Set Y} [Fact (ZLC s)] [Fact (Defined s)] {a : X → s} :
    QMorph a ↔ QMorph (fun x => (a x).val) :=
  (imm_val.qmorph_comp_iff qmorph_val).symm

@[fun_prop] lemma QMorph.subtype_mk {s : Set Y} [Fact (ZLC s)] [Fact (Defined s)]
    (hf : QMorph f) (h : ∀ x, f x ∈ s) : QMorph (fun x => (⟨f x,h x⟩ : s)) :=
  qmorph_subtype_iff.mpr hf

lemma QMorph.arrow_comp {g : Y → Z} (hg : QMorph g) (hf : QMorph f) :
    (hg.comp hf).arrow = hf.arrow ≫ hg.arrow :=
  qonPts_injective (funext fun x => by simp)

private lemma QMorph.imm_arrow_aux {g : Z → Y} {a : X → Z}
    (hf : QMorph f) (hg : QMorph g) (ig : Imm g)
    (ia : IsoMorph a) (e : f = fun x => g (a x)) (k : IsImmersion hg.arrow.hom) :
    IsImmersion hf.arrow.hom := by
  subst f
  have ha := (ig.qmorph_comp_iff hg).mp hf
  rw [hg.arrow_comp ha, SFT.comp_hom]
  have := ha.isIso_hom ia
  infer_instance

lemma QMorph.imm_arrow (hf : QMorph f) (i : Imm f) : IsImmersion hf.arrow.hom := by
  obtain ⟨q,hq,k⟩ := i.exists_qform_arrow hf.defined_range
  exact @QMorph.imm_arrow_aux X Y X _ _ _ qx _ q _ _ _ hf hq i MorphWith.id rfl k

lemma QMorph.openImm_arrow (hf : QMorph f) (i : OpenImm f) : IsOpenImmersion hf.arrow.hom :=
  hf.arrow_property @IsOpenImmersion i.prop

lemma QMorph.closedImm_arrow (hf : QMorph f) (i : ClosedImm f) :
    IsClosedImmersion hf.arrow.hom := by
  have := hf.imm_arrow i.imm
  refine ⟨⟨hf.arrow.hom.isEmbedding, ?_⟩⟩
  rw [← qsch_range hf]
  exact i.zc_range.qsch_closed hf.defined_range

end OAI.AlgebraicGeometry.ZilberPink.AG
