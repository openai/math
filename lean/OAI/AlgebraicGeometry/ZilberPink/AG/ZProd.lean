module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Prod
public import OAI.AlgebraicGeometry.ZilberPink.AG.Components
public import OAI.AlgebraicGeometry.ZilberPink.AG.ImmZ
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty

/-!
# Products and immersions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z W : Type} [Var X] [Var Y] [Var Z] [Var W] {s : Set X} {t : Set Y}

lemma ZC.prod (hs : ZC s) (ht : ZC t) : ZC (s ×ˢ t) :=
  (hs.preimage morph_fst).inter (ht.preimage morph_snd)

lemma ZO.prod (hs : ZO s) (ht : ZO t) : ZO (s ×ˢ t) :=
  (hs.preimage morph_fst).inter (ht.preimage morph_snd)

lemma ZLC.prod (hs : ZLC s) (ht : ZLC t) : ZLC (s ×ˢ t) :=
  (hs.preimage morph_fst).inter (ht.preimage morph_snd)

lemma ZK.prod (hs : ZK s) (ht : ZK t) : ZK (s ×ˢ t) :=
  (hs.preimage morph_fst).inter (ht.preimage morph_snd)

lemma ZC.all_right {u : Set (X × Y)} (hu : ZC u) (t : Set Y) :
    ZC {x | ∀ y ∈ t, (x,y) ∈ u} := by
  simp only [ofPred_forall]
  exact zc_iInter fun _ => zc_iInter fun _ => hu.preimage (Morph.id.prodMk (.const _))

lemma ZI.prod (hs : ZI s) (ht : ZI t) : ZI (s ×ˢ t) := by
  refine zi_iff_closed.mpr ⟨hs.nonempty.prod ht.nonempty, ?_⟩
  intro u v hu hv h
  refine (hs.subset_union (hu.all_right t) (hv.all_right t) ?_).imp
    (fun a _ p => a p.1 _ p.2) (fun a _ p => a p.1 _ p.2)
  intro x hx
  have g : Morph (fun y : Y => (x,y)) := by fun_prop
  exact (ht.subset_union (hu.preimage g) (hv.preimage g)
    (fun _ hy => h ⟨hx,hy⟩)).imp (fun a _ hy => a hy) (fun a _ hy => a hy)

lemma zcl_prod (s : Set X) (t : Set Y) : zcl (s ×ˢ t) = zcl s ×ˢ zcl t := by
  refine (zcl_minimal (prod_mono subset_zcl subset_zcl) (zc_zcl.prod zc_zcl)).antisymm ?_
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have u : ZC ((fun x => (x,y)) ⁻¹' zcl (s ×ˢ t)) :=
    zc_zcl.preimage (Morph.id.prodMk (.const y))
  refine zcl_minimal ?_ u hx
  intro a ha
  have v : ZC ((fun y => (a,y)) ⁻¹' zcl (s ×ˢ t)) :=
    zc_zcl.preimage ((Morph.const a).prodMk .id)
  refine zcl_minimal ?_ v hy
  exact fun _ hb => subset_zcl ⟨ha,hb⟩

lemma Comp.prod {a : Set X} {b : Set Y} (ha : Comp s a) (hb : Comp t b) :
    Comp (s ×ˢ t) (a ×ˢ b) := by
  refine ⟨ha.zi.prod hb.zi, prod_mono ha.subset hb.subset, ?_⟩
  intro u hu h k
  have e := ha.maximal (hu.image morph_fst)
    (fun x hx => ⟨(x,hb.nonempty.some), h ⟨hx,hb.nonempty.some_mem⟩, rfl⟩)
    (image_subset_iff.mpr fun _ hx => (k hx).1)
  have d := hb.maximal (hu.image morph_snd)
    (fun y hy => ⟨(ha.nonempty.some,y), h ⟨ha.nonempty.some_mem,hy⟩, rfl⟩)
    (image_subset_iff.mpr fun _ hy => (k hy).2)
  refine h.antisymm ?_
  rw [e,d]
  exact fun _ hp => ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩

lemma comp_prod_iff {u : Set (X × Y)} :
    Comp (s ×ˢ t) u ↔ ∃ a b, Comp s a ∧ Comp t b ∧ u = a ×ˢ b := by
  constructor
  · intro h
    obtain ⟨a,ha,h₁⟩ := (h.zi.image morph_fst).exists_comp
      (image_subset_iff.mpr fun _ hp => (h.subset hp).1)
    obtain ⟨b,hb,h₂⟩ := (h.zi.image morph_snd).exists_comp
      (image_subset_iff.mpr fun _ hp => (h.subset hp).2)
    exact ⟨a,b,ha,hb,h.eq_of_subset (ha.prod hb) (fun _ hp =>
      ⟨h₁ (mem_image_of_mem _ hp), h₂ (mem_image_of_mem _ hp)⟩)⟩
  · rintro ⟨a,b,ha,hb,rfl⟩; exact ha.prod hb

variable {f : X → Y}

lemma MorphWith.prodMap {P : MorphismProperty Scheme} [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] {g : Z → W}
    (hf : MorphWith P f) (hg : MorphWith P g) : MorphWith P (Prod.map f g) := by
  apply of_morph (hf.morph.prodMap hg.morph)
  rw [hf.morph.arrow_prodMap hg.morph]
  exact SFT.prodMap_property P _ _ hf.prop hg.prop

lemma OpenImm.id : OpenImm (fun x : X => x) := MorphWith.id

lemma OpenImm.comp {g : Y → Z} (hg : OpenImm g) (hf : OpenImm f) :
    OpenImm (fun x => g (f x)) :=
  MorphWith.comp hg hf

lemma OpenImm.prodMap {g : Z → W} (hf : OpenImm f) (hg : OpenImm g) :
    OpenImm (Prod.map f g) :=
  MorphWith.prodMap hf hg

lemma ClosedImm.id : ClosedImm (fun x : X => x) := by
  apply MorphWith.mk (𝟙 _) (fun _ => SFT.pt_id _)
  change IsClosedImmersion (𝟙 (model X).X)
  infer_instance

lemma ClosedImm.comp {g : Y → Z} (hg : ClosedImm g) (hf : ClosedImm f) :
    ClosedImm (fun x => g (f x)) :=
  MorphWith.of_morph (hg.morph.comp hf.morph) (by
    rw [hg.morph.arrow_comp hf.morph, SFT.comp_hom]
    have := hf.prop
    have := hg.prop
    infer_instance)

lemma ClosedImm.prodMap {g : Z → W} (hf : ClosedImm f) (hg : ClosedImm g) :
    ClosedImm (Prod.map f g) :=
  MorphWith.prodMap hf hg

lemma Imm.prodMap {g : Z → W} (hf : Imm f) (hg : Imm g) : Imm (Prod.map f g) :=
  iff.mpr (MorphWith.prodMap (iff.mp hf) (iff.mp hg))

lemma ClosedImm.of_comp {g : Y → Z} (hg : Morph g) (hf : Morph f)
    (h : ClosedImm (fun x => g (f x))) : ClosedImm f :=
  MorphWith.of_morph hf (SFT.isClosedImmersion_of_comp _ hg.arrow (by
    rw [← hg.arrow_comp hf]; exact h.prop))

lemma ClosedImm.prodMk {g : X → Z} (hf : ClosedImm f) (hg : Morph g) :
    ClosedImm (fun x => (f x, g x)) :=
  of_comp morph_fst (hf.morph.prodMk hg) hf

lemma Imm.prodMk {g : X → Z} (hf : Imm f) (hg : Morph g) :
    Imm (fun x => (f x, g x)) :=
  of_comp morph_fst (hf.morph.prodMk hg) hf

lemma Morph.closedImm_graph (hf : Morph f) : ClosedImm (fun x => (x, f x)) :=
  ClosedImm.id.prodMk hf

lemma zc_eq {g : X → Y} (hf : Morph f) (hg : Morph g) : ZC {x | f x = g x} := by
  have e : {x | f x = g x} = (fun x => (x, g x)) ⁻¹' range (fun x => (x, f x)) := by
    ext; simp
  rw [e]
  exact hf.closedImm_graph.zc_range.preimage (Morph.id.prodMk hg)

end OAI.AlgebraicGeometry.ZilberPink.AG
