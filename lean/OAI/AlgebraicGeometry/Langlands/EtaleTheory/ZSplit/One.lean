module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ZSplit
public import OAI.NumberTheory.Langlands.AG.SpacePatch
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Partition
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MV

/-! # Vanishing in dimension one -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.ZSplit

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Site

variable {X Y Z : Spc} {A : Sh etale Y} {n : ℕ}
  {f : Y ⟶ X} {x : A.H n} {s t : Set X.Pt}

/-- Dies on the preimage of s. -/
private def Kill (f : Y ⟶ X) (x : A.H n) (s : Set X.Pt) : Prop :=
  ∀ {Z : Spc} (g : Z ⟶ Y), Set.range (ptMap (g ≫ f)) ⊆ s → A.pullH g n x = 0

private lemma mono (h : Kill f x t) (l : s ⊆ t) : Kill f x s :=
  fun g r => h g (r.trans l)

private lemma kill_range (hf : OpenImm f) {g : Z ⟶ Y} (hg : OpenImm g)
    (hz : A.pullH g n x = 0) :
    Kill f x (Set.range (ptMap (g ≫ f))) := by
  intro W a h
  obtain ⟨b,e⟩ := (hg.comp hf).exists_lift _ h
  have := hf.mono
  exact A.pullH_zero_comp _ _ g hz b ((cancel_mono f).mp e)

variable [Concrete]

open TopologicalSpace

/-- Combine finitely many relatively clopen kills. -/
private lemma kill_partition {ι : Type*} [Fintype ι] (C : ι → Set X.Pt)
    (ho : ∀ i, IsOpen (C i)) (hd : ∀ i, IsOpen (s \ C i))
    (cover : s ⊆ ⋃ i, C i) (k : ∀ i, Kill f x (C i)) :
    Kill f x s := by
  intro Z g h
  have c := continuous_ptMap (g ≫ f)
  have cl i : IsClopen (ptMap (g ≫ f) ⁻¹' C i) := by
    refine ⟨isOpen_compl_iff.mp ?_, (ho i).preimage c⟩
    have e : (ptMap (g ≫ f) ⁻¹' C i)ᶜ = ptMap (g ≫ f) ⁻¹' (s \ C i) :=
      Set.ext fun z => ⟨fun m => ⟨h ⟨z,rfl⟩,m⟩,fun m => m.2⟩
    rw [e]
    exact (hd i).preimage c
  obtain ⟨V,l,e,d⟩ := Fintype.exists_disjointed_le (fun i => (⟨_,cl i⟩ : Clopens Z.Pt))
  have uniq (z : Z.Pt) : ∃! i, z ∈ (V i : Set Z.Pt) := by
    replace e := congrArg (fun v : Clopens Z.Pt => (v : Set Z.Pt)) e
    simp only [Clopens.coe_finset_sup, Finset.mem_univ, Set.iUnion_true] at e
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (cover (h ⟨z,rfl⟩))
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp
      ((Set.ext_iff.mp e z).mpr (Set.mem_iUnion.mpr ⟨j,hj⟩))
    exact ⟨i,hi,fun a ha => by_contra fun n =>
      (show V a ⊓ V i ≤ ⊥ from d n inf_le_left inf_le_right)
        (show z ∈ V a ⊓ V i from ⟨ha,hi⟩)⟩
  apply ((A.pull g).partition_H
    (partition_onSet _ (fun i => (V i).2.2) uniq) n).1
  funext i
  beta_reduce
  rw [map_zero,A.pullH_pullH]
  exact k i _ (by
    rintro _ ⟨z,rfl⟩
    rw [Category.assoc,ptMap_comp]
    exact l i ((Set.ext_iff.mp (range_ptMap_onSet _) _).mp ⟨_,rfl⟩))

private lemma kill_empty (f : Y ⟶ X) (x : A.H n) : Kill f x ∅ :=
  kill_partition (ι := Empty) Empty.elim (fun i => i.elim) (fun i => i.elim)
    (Set.empty_subset _) (fun i => i.elim)

variable [SpectralSpace X.Pt] (h : ZSplit X)
include h

private lemma kill_local (hf : OpenImm f) (x : A.H (n+1))
    (p : X.Pt) (m : p ∈ Set.range (ptMap f)) :
    ∃ s, IsOpen s ∧ IsCompact s ∧ p ∈ s ∧ Kill f x s := by
  obtain ⟨p,rfl⟩ := m
  obtain ⟨Z,g,o,⟨z,rfl⟩,e⟩ := (h.openImm hf).local_zero A n x p
  rw [← ptMap_comp]
  obtain ⟨s,⟨a,b⟩,c,l⟩ := PrespectralSpace.isTopologicalBasis.isOpen_iff.mp
    (o.comp hf).isOpenMap.isOpen_range _ ⟨z,rfl⟩
  exact ⟨s,a,b,c,mono (kill_range hf o e) l⟩

/-- A weak bound on chains of specializations. -/
@[expose] public def Short (T : Type*) [TopologicalSpace T] : Prop :=
  ∀ x y z : T, x ⤳ y → y ⤳ z → x = y ∨ y = z

variable (dim : Short X.Pt)
include dim

private lemma shrink (hf : OpenImm f) (x : A.H (n+1))
    (os : IsOpen s) (ks : IsCompact s) (ot : IsOpen t) (kt : IsCompact t)
    (l : s ∩ t ⊆ Set.range (ptMap f)) :
    ∃ w ⊆ t, IsOpen w ∧ s ∪ w = s ∪ t ∧ Kill f x (s ∩ w) := by
  choose C o k m a using fun p : ↥(s ∩ t : Set X.Pt) => kill_local h hf x p (l p.prop)
  have compact : IsCompact (s ∩ t) :=
    QuasiSeparatedSpace.inter_isCompact s t os ks ot kt
  obtain ⟨I,r⟩ := compact.elim_finite_subcover C o (fun _ hp => Set.mem_iUnion.mpr ⟨_,m ⟨_,hp⟩⟩)
  obtain ⟨w,l,ow,e,d⟩ := shrink_dim_one dim os ks ot
    (fun i : I => C i) (fun i => o i) (fun i => k i)
  refine ⟨w,l,ow,e,kill_partition (fun i : I => C i) (fun i => o i) d ?_ (fun i => a i)⟩
  intro p hp
  obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp (r ⟨hp.1,l hp.2⟩)
  exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hp⟩

omit [SpectralSpace X.Pt] h dim in
private lemma pair (f : Y ⟶ X) (os : IsOpen s) (ot : IsOpen t)
    (e : Set.range (ptMap f) ⊆ s ∪ t) :
    ∃ (U V : Spc) (u : U ⟶ Y) (v : V ⟶ Y),
      OpenImm u ∧ OpenImm v ∧ etale.Binary u v ∧
      Set.range (ptMap u) = ptMap f ⁻¹' s ∧
      Set.range (ptMap v) = ptMap f ⁻¹' t ∧
      Set.range (ptMap (pb.fst u v ≫ u)) = ptMap f ⁻¹' (s ∩ t) := by
  let u := (Y.onSet (ptMap f ⁻¹' s)).ι
  let v := (Y.onSet (ptMap f ⁻¹' t)).ι
  have ou := openImm_onSet (os.preimage (continuous_ptMap f))
  have ov := openImm_onSet (ot.preimage (continuous_ptMap f))
  have cu : etale.Chart u := Spatial.chart ou
  have cv : etale.Chart v := Spatial.chart ov
  refine ⟨_,_,u,v,ou,ov,⟨cu,cv,ou.mono,ov.mono,?_⟩,range_ptMap_onSet _,range_ptMap_onSet _,?_⟩
  · intro p
    rcases e ⟨p.loc,rfl⟩ with m|m
    · exact .inl (etale.map_lift cu p (by unfold u; rwa [range_ptMap_onSet]))
    · exact .inr (etale.map_lift cv p (by unfold v; rwa [range_ptMap_onSet]))
  · rw [ptMap_comp',Set.range_comp,(pb.isPullback _ _).range_ptMap,
      Set.image_preimage_eq_inter_range]
    unfold u v
    rw [range_ptMap_onSet,range_ptMap_onSet, Set.inter_comm]
    rfl

omit [SpectralSpace X.Pt] [Concrete] h dim in
private lemma range {g : Z ⟶ Y} (e : Set.range (ptMap g) = ptMap f ⁻¹' s) :
    Set.range (ptMap (g ≫ f)) = s ∩ Set.range (ptMap f) := by
  rw [ptMap_comp',Set.range_comp,e,Set.image_preimage_eq_inter_range]

omit [SpectralSpace X.Pt] [Concrete] h dim in
private lemma rz {u : Z ⟶ Y} {W : Spc} {v : W ⟶ Y} {c : W ⟶ Z}
    (e : c ≫ u = v) (y) (z : (A.pull u).pullH c n y = 0) :
    (A.resolved.res c e).H n y = 0 := by
  subst v
  exact z

private lemma vanish_union
    (hf : OpenImm f)
    (os : IsOpen s) (ks : IsCompact s) (ot : IsOpen t) (kt : IsCompact t)
    (r : Set.range (ptMap f) = s ∪ t)
    {x : A.H (n+2)} (l : Kill f x s) (m : Kill f x t) :
    x = 0 := by
  obtain ⟨_,_,u,v,ou,ov,p,ru,rv,e⟩ := pair f os ot r.le
  have mv := p.sh (pb.isPullback u v) A
  obtain ⟨y,rfl⟩ := (mv.exact_left (n+1) x).mp
    ⟨l u (by rw [range ru];exact Set.inter_subset_left),
     m v (by rw [range rv];exact Set.inter_subset_left)⟩
  have openW := (ov.pb_fst u).comp ou
  obtain ⟨w,sub,o,eq,k⟩ := shrink (A := A.pull (pb.fst u v ≫ u))
    h dim (openW.comp hf) y os ks ot kt (by
      rw [range e,r]; exact fun _ d => ⟨d,.inl d.1⟩)
  obtain ⟨_,_,u',v',_,_,p',ru',rv',e'⟩ := pair f os o (r.trans eq.symm).le
  obtain ⟨a,ha⟩ := ou.exists_lift u' (ru'.trans ru.symm).le
  obtain ⟨b,hb⟩ := ov.exists_lift v' (by rw [rv',rv];exact Set.preimage_mono sub)
  obtain ⟨c,hc⟩ := openW.exists_lift (pb.fst u' v' ≫ u') (by
    rw [e',e];exact Set.preimage_mono (fun _ d => ⟨d.1,sub d.2⟩))
  have z := rz hc y (k c (by
    rw [← Category.assoc,hc,range e'];exact Set.inter_subset_left))
  have := ou.mono
  have := ov.mono
  have mv' := p'.sh (pb.isPullback u' v') A
  have comp := A.resolved.mv_refine (pb.condition u v).symm (pb.condition u' v').symm
    mv mv' a ha b hb c hc (n+1) y
  rw [z,map_zero] at comp
  exact comp.symm

variable {B : Sh etale X}

omit [SpectralSpace X.Pt] [Concrete] h dim in
private lemma pull {x : B.H n} (l : Kill (𝟙 X) x s) (f : Y ⟶ X) :
    Kill f (B.pullH f n x) s := by
  intro _ g m
  rw [B.pullH_pullH]
  exact l _ m

/-- On a spectral space of dimension at most one where étale covers
split Zariski locally, all étale cohomology above degree one vanishes. -/
public theorem high (B : Sh etale X) (n) : Subsingleton (B.H (n+2)) := by
  suffices ∀ x : B.H (n+2), x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  have oid := OpenImm.of_isIso (𝟙 X)
  have all := isCompact_univ.induction_on
    (p := fun s => ∃ t, s ⊆ t ∧ IsOpen t ∧ IsCompact t ∧ Kill (𝟙 X) x t)
    ⟨_,le_rfl,isOpen_empty,isCompact_empty,kill_empty _ _⟩
    (fun _ _ l ⟨_,r,k⟩ => ⟨_,l.trans r,k⟩) ?union ?loc
  case union =>
    rintro _ _ ⟨s,ls,os,ks,hs⟩ ⟨t,lt,ot,kt,ht⟩
    refine ⟨_, Set.union_subset_union ls lt, os.union ot, ks.union kt, ?_⟩
    have oi := openImm_onSet (os.union ot)
    have z := vanish_union h dim oi os ks ot kt (range_ptMap_onSet _) (pull hs _) (pull ht _)
    have k : Kill _ _ _ := kill_range oid oi z
    rwa [Category.comp_id,range_ptMap_onSet] at k
  case loc =>
    intro p _
    obtain ⟨s,o,k,m,w⟩ := kill_local h oid x p ⟨p,ptMap_id _⟩
    exact ⟨s,mem_nhdsWithin_of_mem_nhds (o.mem_nhds m),s,le_rfl,o,k,w⟩
  obtain ⟨_,l,_,_,w⟩ := all
  rw [← B.pullH_id _ x]
  exact w _ (fun _ _ => l trivial)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.ZSplit
