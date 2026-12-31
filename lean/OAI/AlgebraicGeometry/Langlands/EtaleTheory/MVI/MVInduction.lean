module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.ImageCover

/-!
# Binary open cover induction

For qc separated schemes, a property stable by binary covers can be checked
on a basis of open affines. We work on objects over a fixed base.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.MVI

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space

variable {S : Space ℤ} {X U V W : Over S}

public structure Binary (i : U ⟶ X) (j : V ⟶ X)
    (u : W ⟶ U) (v : W ⟶ V) : Prop where
  fst : OpenImm i.left
  snd : OpenImm j.left
  cover : ∀ x, x ∈ Set.range (ptMap i.left) ∨ x ∈ Set.range (ptMap j.left)
  inter : IsPullback u.left v.left i.left j.left

@[expose] public def Stable {X : Over S} (P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop) : Prop :=
  ∀ ⦃Y U V W⦄ (f : Y ⟶ X) (i : U ⟶ Y) (j : V ⟶ Y) (u : W ⟶ U) (v : W ⟶ V),
    Binary i j u v → OpenImm f.left → QcSepScheme Y.left →
    QcSepScheme U.left → QcSepScheme V.left → QcSepScheme W.left →
    P (i ≫ f) → P (j ≫ f) → P (u ≫ i ≫ f) → P f

abbrev R (f : U ⟶ X) : Set X.left.Pt := Set.range (ptMap f.left)

lemma R_comp (f : U ⟶ V) (g : V ⟶ X) : R (f ≫ g) = ptMap g.left '' R f := by
  rw [R, Over.comp_left, ptMap_comp', Set.range_comp]

lemma realization (f : U ⟶ X) {s : Set X.left.Pt} (hs : IsOpen s) (h : s ⊆ R f) :
    ∃ (V : Over S) (i : V ⟶ U), OpenImm i.left ∧ R (i ≫ f) = s := by
  let t := ptMap f.left ⁻¹' s
  let k := (U.left.onSet t).ι
  refine ⟨Over.mk (k ≫ U.hom), Over.homMk k rfl,
    openImm_onSet (hs.preimage (continuous_ptMap _)), ?_⟩
  rw [R_comp]
  change _ '' Set.range (ptMap (U.left.onSet t).ι) = s
  rw [range_ptMap_onSet]
  exact Set.image_preimage_eq_of_subset h

public lemma pull (f : U ⟶ X) (g : V ⟶ X) :
    ∃ (W : Over S) (u : W ⟶ U) (v : W ⟶ V), IsPullback u.left v.left f.left g.left := by
  refine ⟨Over.mk (pb.fst f.left g.left ≫ U.hom), Over.homMk (pb.fst ..) rfl,
    Over.homMk (pb.snd f.left g.left) ?_,
    pb.isPullback f.left g.left⟩
  change pb.snd f.left g.left ≫ V.hom = pb.fst f.left g.left ≫ U.hom
  rw [← Over.w f, ← Over.w g, (pb.isPullback f.left g.left).w_assoc]

lemma R_inter {f : U ⟶ X} {g : V ⟶ X} {u : W ⟶ U} {v : W ⟶ V}
    (h : IsPullback u.left v.left f.left g.left) : R (u ≫ f) = R f ∩ R g := by
  rw [R_comp, R, h.range_ptMap, Set.image_preimage_eq_inter_range, Set.inter_comm]

variable (P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop)

structure holds (s : Set X.left.Pt) : Prop where
  opn : IsOpen s
  compact : IsCompact s
  sat : ∀ ⦃Y⦄ (f : Y ⟶ X), OpenImm f.left → R f = s → P f

section

variable [QcSepScheme X.left]

lemma qc {f : U ⟶ X} (hf : OpenImm f.left) {s} (hs : IsCompact s) (e : R f = s) :
    QcSepScheme U.left where
  toIsScheme := hf.scheme
  compact := ⟨hf.pt.isEmbedding.isCompact_iff.mpr <| by rwa [Set.image_univ,← R,e]⟩
  separated := by
    have h := hf.separated.comp (QcSepScheme.sep X.left)
    rwa [Subsingleton.elim (f.left ≫ toPt _) (toPt _)] at h

lemma union (stable : Stable P) {s t} (hs : holds P s) (ht : holds P t)
    (h : holds P (s ∩ t)) : holds P (s ∪ t) := by
  have c := hs.compact.union ht.compact
  refine ⟨hs.opn.union ht.opn,c,?_⟩
  intro Y f hf e
  obtain ⟨U,i,hi,ei⟩ := realization f hs.opn (e ▸ Set.subset_union_left)
  obtain ⟨V,j,hj,ej⟩ := realization f ht.opn (e ▸ Set.subset_union_right)
  obtain ⟨W,u,v,sq⟩ := pull i j
  have I : OpenImm (i ≫ f).left := hi.comp hf
  have J : OpenImm (j ≫ f).left := hj.comp hf
  have K : OpenImm (u ≫ i ≫ f).left := (hj.base sq.flip).comp I
  have ek : R (u ≫ i ≫ f) = s ∩ t := by
    rw [← Category.assoc,R_comp,R_inter sq,Set.image_inter hf.injective,
      ← R_comp,← R_comp,ei,ej]
  refine stable f i j u v ⟨hi,hj,?_,sq⟩ hf (qc hf c e) (qc I hs.compact ei)
    (qc J ht.compact ej) (qc K h.compact ek) (hs.sat _ I ei) (ht.sat _ J ej) (h.sat _ K ek)
  intro y
  have hy : ptMap f.left y ∈ R f := ⟨_,rfl⟩
  rw [e,← ei,← ej,R_comp,R_comp,← Set.image_union] at hy
  obtain ⟨z,hz,r⟩ := hy
  exact hf.injective r ▸ hz

structure patch (s : Set X.left.Pt) : Prop where
  aff : ∃ (Y : Over S) (f : Y ⟶ X), OpenImm f.left ∧ IsAffine Y.left ∧ R f = s
  mem : ∀ ⦃Y⦄ (f : Y ⟶ X), OpenImm f.left → IsAffine Y.left → R f ⊆ s → P f

lemma patch_inter {s t} (hs : patch P s) (ht : patch P t) : patch P (s ∩ t) := by
  obtain ⟨U,f,hf,af,rfl⟩ := hs.aff
  obtain ⟨V,g,hg,ag,rfl⟩ := ht.aff
  obtain ⟨W,u,v,sq⟩ := pull f g
  have a : Affine f.left := Affine.of_comp (af.affine IsAffine.pt _) (QcSepScheme.sep _)
  exact ⟨⟨W, u ≫ f, (hg.base sq.flip).comp hf, (a.base sq).isAffine ag, R_inter sq⟩,
    fun _ k hk ak e => hs.mem k hk ak (e.trans Set.inter_subset_left)⟩

omit [QcSepScheme X.left] in
lemma patch_holds {s} (hs : patch P s) : holds P s := by
  obtain ⟨U,f,hf,af,rfl⟩ := hs.aff
  have := af.qcSepScheme
  refine ⟨hf.pt.isOpen_range,isCompact_range (continuous_ptMap f.left),?_⟩
  intro V g hg e
  obtain ⟨k,h⟩ := hg.exists_lift f.left e.ge
  obtain ⟨l,j⟩ := hf.exists_lift g.left e.le
  have := hf.mono
  have := hg.mono
  exact hs.mem g hg (af.of_iso ⟨k,l,by rw [← cancel_mono f.left,Category.assoc,j,h,Category.id_comp],
    by rw [← cancel_mono g.left,Category.assoc,h,j,Category.id_comp]⟩) e.le

lemma finite (st : Stable P) (he : holds P ∅) {ι : Type*} (s : Finset ι)
    (u : ι → Set X.left.Pt) (hu : ∀ i, patch P (u i)) :
    holds P (⋃ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simpa
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    refine union P st (patch_holds P (hu a)) (ih u hu) ?_
    simpa [Set.inter_iUnion] using ih _ (fun i => patch_inter P (hu a) (hu i))

public lemma induction (st : Stable P)
    (he : ∀ ⦃Y⦄ (f : Y ⟶ X), OpenImm f.left → IsAffine Y.left → IsEmpty Y.left.Pt → P f)
    (hl : ∀ x : X.left.Pt, ∃ s : Set X.left.Pt, IsOpen s ∧ x ∈ s ∧
      ∀ ⦃Y⦄ (f : Y ⟶ X), OpenImm f.left → IsAffine Y.left →
        Set.range (ptMap f.left) ⊆ s → P f) :
    P (𝟙 X) := by
  have emp : holds P ∅ := by
    refine ⟨isOpen_empty,isCompact_empty,?_⟩
    intro Y f hf e
    have h : IsEmpty Y.left.Pt := ⟨fun y => e.le (show ptMap f.left y ∈ R f from ⟨_,rfl⟩)⟩
    have := hf.scheme
    exact he f hf (IsAffine.of_empty h) h
  have pc (x : X.left.Pt) : ∃ u, patch P u ∧ x ∈ u := by
    obtain ⟨s,op,m,h⟩ := hl x
    obtain ⟨A,p,ch,hp,sub⟩ := IsScheme.exists_chart_subset op m
    exact ⟨_,⟨⟨Over.mk (ofPoint p ≫ X.hom), Over.homMk _ rfl, ch, IsAffine.spec A,
      range_ptMap_ofPoint p⟩,fun _ f hf af k => h f hf af (k.trans sub)⟩,hp⟩
  choose u hu mem using pc
  obtain ⟨s,c⟩ := isCompact_univ.elim_finite_subcover u (fun x => (patch_holds P (hu x)).opn)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem x⟩)
  refine (finite P st emp s u hu).sat _ (OpenImm.of_isIso (𝟙 X.left)) ?_
  rw [← c.antisymm (Set.subset_univ _)]
  exact Set.eq_univ_of_forall fun x => ⟨x,ptMap_id x⟩

public lemma induction_affine (st : Stable P)
    (ha : ∀ ⦃Y⦄ (f : Y ⟶ X), OpenImm f.left → IsAffine Y.left → P f) :
    P (𝟙 X) :=
  induction P st (fun _ f h a _ => ha f h a)
    (fun _ => ⟨_,isOpen_univ,trivial,fun _ f h a _ => ha f h a⟩)

end

variable {T : Space ℤ} {Y : Over T} {i : U ⟶ X} {j : V ⟶ X} {u : W ⟶ U} {v : W ⟶ V}

public lemma cart (i : U ⟶ X) (f : Y.left ⟶ X.left) :
    ∃ (A : Over T) (a : A ⟶ Y) (p : A.left ⟶ U.left),
      IsPullback p a.left i.left f :=
  ⟨Over.mk (pb.snd i.left f ≫ Y.hom),Over.homMk _ rfl,pb.fst _ _,pb.isPullback ..⟩

public lemma Binary.base (h : Binary i j u v) (f : Y.left ⟶ X.left) :
    ∃ (A B C : Over T) (a : A ⟶ Y) (b : B ⟶ Y) (c : C ⟶ A) (d : C ⟶ B)
      (p : A.left ⟶ U.left) (q : B.left ⟶ V.left) (r : C.left ⟶ W.left),
      Binary a b c d ∧ IsPullback p a.left i.left f ∧ IsPullback q b.left j.left f ∧
        IsPullback r c.left u.left p := by
  obtain ⟨A,a,p,hp⟩ := cart i f
  obtain ⟨B,b,q,hq⟩ := cart j f
  obtain ⟨C,c,d,sq⟩ := pull a b
  have w : (c.left ≫ p) ≫ i.left = (d.left ≫ q) ≫ j.left := by
    rw [Category.assoc,Category.assoc,hp.w,hq.w,sq.w_assoc]
  refine ⟨A,B,C,a,b,c,d,p,q,h.inter.lift _ _ w,⟨h.fst.base hp,h.snd.base hq,?_,sq⟩,hp,hq,?_⟩
  · intro y
    rw [hp.flip.range_ptMap,hq.flip.range_ptMap]
    exact h.cover _
  · refine IsPullback.of_right ?_ (h.inter.lift_fst ..) h.inter.flip
    rw [h.inter.lift_snd,hp.w]
    exact sq.flip.paste_horiz hq

public lemma Binary.base_over (h : Binary i j u v) {Y : Over S} (f : Y ⟶ X) :
    ∃ (A B C : Over S) (a : A ⟶ Y) (b : B ⟶ Y) (c : C ⟶ A) (d : C ⟶ B)
      (p : A ⟶ U) (q : B ⟶ V) (r : C ⟶ W),
      Binary a b c d ∧ IsPullback p.left a.left i.left f.left ∧
        IsPullback q.left b.left j.left f.left ∧ IsPullback r.left c.left u.left p.left := by
  obtain ⟨A,_,_,_,_,_,_,p,q,r,m,n,k,l⟩ := h.base (Y:=Y) f.left
  have hp : p ≫ U.hom = A.hom := by rw [← Over.w i,n.w_assoc,Over.w,Over.w]
  refine ⟨_,_,_,_,_,_,_,Over.homMk p hp,Over.homMk q ?_,Over.homMk r ?_,m,n,k,l⟩
  · rw [← Over.w j,k.w_assoc,Over.w,Over.w]
  · rw [← Over.w u,l.w_assoc,hp,Over.w]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.MVI
