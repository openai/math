module

public import OAI.Geometry.PlaneColoring.Pants.Planar
public import OAI.Geometry.PlaneColoring.Pants.Hole
public import OAI.Geometry.PlaneColoring.LimitingFrontier
import OAI.Geometry.PlaneColoring.Carrier.Properties
import OAI.GeometricTopology.Continuum.BoundaryBumping

open OAI.GeometricTopology.Continuum

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pants

open Set Filter _root_.Topology Metric
open scoped ComplexConjugate

/-! Closed sides and contour neighborhoods. -/

/-- A clopen piece of a closed set. -/
structure Piece (S A : Set ℂ) : Prop where
  sub : A ⊆ S
  closed : IsClosed A
  diff : IsClosed (S \ A)

namespace Piece

variable {S A K : Set ℂ}

lemma inter (h : Piece S A) (hk : IsClosed K) : Piece (S ∩ K) (A ∩ K) := by
  refine ⟨fun _ hx => ⟨h.sub hx.1,hx.2⟩, h.closed.inter hk, ?_⟩
  rw [show (S ∩ K) \ (A ∩ K) = (S \ A) ∩ K by ext; simp; tauto]
  exact h.diff.inter hk

lemma trans (h : Piece S A) (hk : Piece A K) : Piece S K := by
  refine ⟨hk.sub.trans h.sub, hk.closed, ?_⟩
  have e : S \ K = (S \ A) ∪ (A \ K) := by
    ext x
    constructor
    · rintro ⟨hs, hk⟩
      by_cases ha : x ∈ A
      · exact .inr ⟨ha,hk⟩
      · exact .inl ⟨hs,ha⟩
    · rintro (⟨hs,ha⟩ | ⟨ha,hk⟩)
      · exact ⟨hs, fun hx => ha (hk.sub hx)⟩
      · exact ⟨h.sub ha,hk⟩
  rw [e]
  exact h.diff.union hk.diff

lemma of_union (ha : IsClosed A) (hk : IsClosed K) (d : Disjoint A K) : Piece (A ∪ K) A := by
  refine ⟨subset_union_left, ha, ?_⟩
  have e : (A ∪ K) \ A = K :=
    Subset.antisymm (fun _ hx => hx.1.resolve_left hx.2)
      (fun _ hx => ⟨.inr hx,disjoint_right.mp d hx⟩)
  rwa [e]

lemma captures (h : Piece S A) (hk : IsPreconnected K) (hs : K ⊆ S)
    (he : (K ∩ A).Nonempty) : K ⊆ A := by
  intro x hx
  by_contra hn
  have cov : K ⊆ A ∪ (S \ A) := fun y hy =>
    (em (y ∈ A)).imp_right fun h => ⟨hs hy,h⟩
  obtain ⟨_,_,ha,_,h⟩ := isPreconnected_closed_iff.mp hk _ _ h.closed h.diff cov he
    ⟨_,hx,hs hx,hn⟩
  exact h ha

/-- Swallow target points if their components are confined locally. -/
lemma exists_small (hs : IsClosed S) (hk : IsCompact K) {p : ℂ} {r : ℝ}
    (h : ∀ A, IsPreconnected A → A ⊆ S → (A ∩ K).Nonempty → A ⊆ ball p r) :
    ∃ A, Piece S A ∧ IsCompact A ∧ S ∩ K ⊆ A ∧ A ⊆ ball p r := by
  let S' := S ∩ closedBall p r
  have hs' : IsCompact S' := (isCompact_closedBall ..).inter_left hs
  have hex (x : ↥(S ∩ K)) :
      ∃ V, IsOpen V ∧ x.val ∈ V ∧ V ⊆ ball p r ∧ IsCompact (S ∩ V) := by
    have hb := h {x.val} isPreconnected_singleton
      (singleton_subset_iff.mpr x.property.1) ⟨_,rfl,x.property.2⟩
    have hx : x.val ∈ S' := ⟨x.property.1,ball_subset_closedBall (hb rfl)⟩
    obtain ⟨V,op,hxv,sub,cp⟩ := component_pocket hs' hx isOpen_ball
      (h _ isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset S' x.val).trans inter_subset_left)
        ⟨_,mem_connectedComponentIn hx,x.property.2⟩)
    have e : S' ∩ V = S ∩ V := by
      unfold S'
      rw [inter_assoc, inter_eq_self_of_subset_right (sub.trans ball_subset_closedBall)]
    exact ⟨_,op,hxv,sub,e ▸ cp⟩
  choose V op hit sub cp using hex
  obtain ⟨t,ht⟩ := (hk.inter_left hs).elim_finite_subcover V op
    (fun x hx => mem_iUnion.mpr ⟨_, hit ⟨x,hx⟩⟩)
  let U := ⋃ i ∈ t, V i
  have hb : U ⊆ ball p r := iUnion₂_subset fun i _ => sub i
  have hc : IsCompact (S ∩ U) := by
    unfold U
    simp only [inter_iUnion]
    exact t.finite_toSet.isCompact_biUnion fun i _ => cp i
  refine ⟨_, ⟨inter_subset_left,hc.isClosed,?_⟩, hc,
    subset_inter inter_subset_left ht, inter_subset_right.trans hb⟩
  have hu : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun _ => op i
  simpa using hs.sdiff hu

end Piece

variable {P : Post} (C : Carrier P)

/-- Neighborhood construction for expanding past a piece of a side,
with frontier also avoiding the dust. -/
lemma contour {S A K U : Set ℂ} (h : Piece S A)
    (hk : IsCompact K) (ha : A ⊆ K) (hsa : S ∩ K ⊆ A)
    (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ N, IsCompact N ∧ K ⊆ interior N ∧ N ⊆ U ∧
      Disjoint (frontier N) S ∧ Disjoint (frontier N) C.dust := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball 0
  let B := closedBall (0:ℂ) r
  have cb := isCompact_closedBall (0:ℂ) r
  let W := ball (0:ℂ) r ∩ (U \ (S \ A))
  have hw : IsOpen W := isOpen_ball.inter (hu.sdiff h.diff)
  have hkw : K ⊆ W := fun _ hx =>
    ⟨hr hx, hku hx, fun h => h.2 (hsa ⟨h.1,hx⟩)⟩
  have hd : Dust (B ∩ C.dust) := C.isDust_dust.mono inter_subset_right
  obtain ⟨V,hv,hkv,hvw,dis⟩ := hd.exists_open_frontier
    (cb.inter_right C.closed_dust) hk.isClosed hw hkw
  have hvb : closure V ⊆ B := fun _ hx => ball_subset_closedBall (hvw hx).1
  have hki := hkv.trans (interior_maximal subset_closure hv)
  refine ⟨_, cb.of_isClosed_subset isClosed_closure hvb, hki,
    (fun _ hx => (hvw hx).2.1), disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro x hx hs
    exact (hvw (isClosed_closure.frontier_subset hx)).2.2
      ⟨hs, fun hxA => hx.2 (hki (ha hxA))⟩
  · intro x hx hd
    exact disjoint_left.mp dis (frontier_closure_subset hx)
      ⟨hvb (isClosed_closure.frontier_subset hx),hd⟩

variable (U : Finset Color)

/-- Sites with an entry flipped into this side. -/
def inactive : Set ℂ := {x | ∃ t ∈ C.pal x, P.Witness t U}

def side : Set ℂ := C.active U ∪ inactive C U

lemma sides {x : ℂ} : x ∈ side C U ∨ x ∈ side C Uᶜ := by
  obtain ⟨t,ht⟩ := C.nonempty x
  by_cases hu : P.Witness t U
  · exact .inl (.inr ⟨_,ht,hu⟩)
  by_cases hv : P.Witness t Uᶜ
  · exact .inr (.inr ⟨_,ht,hv⟩)
  by_cases h : P.color t ∈ U
  · exact .inl (.inl ⟨_,ht,h,hv⟩)
  · exact .inr (.inl ⟨_,ht,Finset.mem_compl.mpr h,by rwa [compl_compl]⟩)

lemma inactive_closed : IsClosed (inactive C U) :=
  C.isClosed_hit (A := {t | P.Witness t U}) ⟨P.lc_witness {f | ¬ f U}⟩

lemma side_closed : IsClosed (side C U) :=
  (C.closed_active U).union (inactive_closed C U)

lemma active_disjoint : Disjoint (C.active U) (inactive C U) := by
  apply disjoint_left.mpr
  rintro x ⟨s,hs,hc,-⟩ ⟨t,ht,hw⟩
  rcases eq_or_ne t s with rfl | hn
  · exact hw.notMem hc
  · exact hw.edge (C.edge ht hs hn) hc

lemma active_piece : Piece (side C U) (C.active U) :=
  .of_union (C.closed_active U) (inactive_closed C U) (active_disjoint C U)

lemma inactive_piece : Piece (side C U) (inactive C U) := by
  rw [side,union_comm]
  exact .of_union (inactive_closed C U) (C.closed_active U) (active_disjoint C U).symm

lemma active_or_inactive {K} (hk : IsPreconnected K) (h : K ⊆ side C U) :
    K ⊆ C.active U ∨ K ⊆ inactive C U := by
  by_cases hn : (K ∩ C.active U).Nonempty
  · exact .inl ((active_piece C U).captures hk h hn)
  · exact .inr fun _ hx => (h hx).resolve_left (fun ha => hn ⟨_,hx,ha⟩)

/-- Active sites represented in a pocket. -/
def pocketSites (A : Set P.Token) : Set ℂ :=
  {x | ∃ t, C.ActEntry U x t ∧ t ∈ A}

variable {C U} {A : Set P.Token}

lemma pocket_all (h : P.IsPocket U A) {x t}
    (hx : x ∈ pocketSites C U A) (ht : C.ActEntry U x t) : t ∈ A := by
  obtain ⟨s,hs,ha⟩ := hx
  rcases eq_or_ne s t with rfl|hne
  · exact ha
  · exact h.edge (C.edge hs.1 ht.1 hne) ha ht.2.1

lemma pocket_piece (h : P.IsPocket U A) : Piece (side C U) (pocketSites C U A) := by
  apply (active_piece C U).trans
  have closed (B : Set P.Token) (hb : IsClosed B) : IsClosed (pocketSites C U B) :=
    P.isClosed_exists C.proper.continuous
      ((C.closed_actEntry U).inter (hb.preimage continuous_snd))
      (fun _ _ h => C.position h.1.1)
  have e : C.active U \ pocketSites C U A = pocketSites C U Aᶜ := by
    ext x
    constructor
    · rintro ⟨⟨t,ht⟩,hn⟩
      exact ⟨_,ht,fun ha => hn ⟨_,ht,ha⟩⟩
    · rintro ⟨t,ht,hn⟩
      exact ⟨⟨_,ht⟩, fun hx => hn (pocket_all h hx ht)⟩
  refine ⟨?_, closed A h.clopen.isClosed, e.symm ▸ closed _ h.clopen.compl.isClosed⟩
  rintro x ⟨t,ht,-⟩
  exact ⟨_,ht⟩

lemma pocket_diam (h : P.IsPocket U A) (hc : C.Close 1) {x y}
    (hx : x ∈ pocketSites C U A) (hy : y ∈ pocketSites C U A) :
    dist x y ≤ 12 := by
  obtain ⟨t,ht,ha⟩ := hx
  obtain ⟨s,hs,hb⟩ := hy
  have hd := h.diam ha hb (C.position ht.1) (C.position hs.1)
  have tri := dist_triangle4 x (C.proj x) (C.proj y) y
  rw [dist_comm (C.proj y) y] at tri
  linarith [hc x, hc y]

def LightBound (C : Carrier P) : Prop :=
  ∀ s : Set ℂ, IsPreconnected s → (∀ x ∈ s, ∃ t ∈ C.pal x, P.Light t) →
    ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 3

lemma LightBound.inactive_diam (h : LightBound C) {K} (hk : IsPreconnected K)
    (hs : K ⊆ inactive C U) : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 3 := by
  apply h _ hk
  intro x hx
  obtain ⟨t,ht,hw⟩ := hs hx
  exact ⟨t,ht,_,hw⟩

lemma LightBound.inactive_patch (h : LightBound C) (U : Finset Color) (p : ℂ) :
    ∃ A, Piece (inactive C U) A ∧ IsCompact A ∧
      inactive C U ∩ closedBall p 3 ⊆ A ∧ A ⊆ ball p 20 := by
  apply Piece.exists_small (inactive_closed C U) (isCompact_closedBall ..)
  rintro K hk hs ⟨x,hx,hxb⟩ y hy
  rw [mem_ball]
  linarith [mem_closedBall.mp hxb, h.inactive_diam hk hs y hy x hx, dist_triangle y x p]

lemma side_diam (h : LightBound C) (hc : C.Close 1) {K} (hk : IsPreconnected K)
    (hs : K ⊆ side C U) {x y} (hx : x ∈ K) (hy : y ∈ K)
    (safe : ¬ P.Dangerous U (C.proj x)) : dist y x ≤ 12 := by
  rcases active_or_inactive C U hk hs with ha|hi
  · obtain ⟨t,ht⟩ := ha hx
    obtain ⟨A,hp,htA⟩ : ∃ A, P.IsPocket U A ∧ t ∈ A := by
      by_contra! hn
      exact safe ⟨t,ht.2.1,C.position ht.1,hn⟩
    have hx' : x ∈ pocketSites C U A := ⟨_,ht,htA⟩
    have hall := (pocket_piece hp).captures hk hs ⟨_,hx,hx'⟩
    exact pocket_diam hp hc (hall hy) hx'
  · exact (h.inactive_diam hk hi y hy x hx).trans (by norm_num)

lemma Hole.small_closure (H : Hole) : closure H.D ⊆ closedBall H.p 4 :=
  closure_minimal H.small isClosed_closedBall

lemma Hole.compact (H : Hole) : IsCompact (closure H.D) :=
  (isCompact_closedBall ..).of_isClosed_subset isClosed_closure H.small_closure

structure Around (H : Hole) (K : Set ℂ) : Prop extends Enclosure K where
  home : H.D ⊆ interior K

namespace Around

variable {H : Hole} {K : Set ℂ} (r : Around H K)
include r

lemma interior_p : H.p ∈ interior K := r.home H.home
lemma mem_p : H.p ∈ K := interior_subset r.interior_p

lemma conn : IsConnected (frontier K) := r.connected_frontier ⟨_,r.mem_p⟩

lemma out : frontier K ⊆ H.Dᶜ := fun _ hx h => hx.2 (r.home h)

lemma connected_half : IsConnected (halfCover H.g (frontier K)) :=
  (H.diff.mono r.out).transfer_half (r.half r.interior_p)

lemma inactive_near (h : LightBound C) (hs : frontier K ⊆ inactive C U) :
    frontier K ⊆ closedBall H.p 3 := by
  intro x hx
  have hd : frontier K ⊆ closedBall x 3 :=
    fun _ hy => h.inactive_diam r.conn.isPreconnected hs _ hy _ hx
  rw [mem_closedBall,dist_comm]
  exact disk_of_frontier r.compact hd r.mem_p

lemma pocket_near (hp : P.IsPocket U A) (hc : C.Close 1)
    (hs : frontier K ⊆ pocketSites C U A) :
    pocketSites C U A ⊆ closedBall H.p 12 := by
  intro x hx
  have hd : frontier K ⊆ closedBall x 12 :=
    fun _ hy => pocket_diam hp hc (hs hy) hx
  rw [mem_closedBall,dist_comm]
  exact disk_of_frontier r.compact hd r.mem_p

end Around

/-- Initial enclosure of one hole, kept within a moderate radius. -/
lemma initial (H : Hole) (h : LightBound C) (hc : C.Close 1)
    (safe : ∀ x ∈ closure H.D, ¬ P.Dangerous U (C.proj x)) :
    ∃ K, Around H K ∧ K ⊆ closedBall H.p 20 ∧
      Disjoint (frontier K) (side C U) ∧ Disjoint (frontier K) C.dust := by
  have patch : ∃ A, Piece (side C U) A ∧ IsCompact A ∧
      side C U ∩ closure H.D ⊆ A ∧ A ⊆ ball H.p 20 := by
    apply Piece.exists_small (side_closed C U) H.compact
    rintro K hk hs ⟨x,hx,hxd⟩ y hy
    rw [mem_ball]
    linarith [mem_closedBall.mp (H.small_closure hxd), dist_triangle y x H.p,
      side_diam h hc hk hs hx hy (safe x hxd)]
  obtain ⟨A,hp,ha,hs,hab⟩ := patch
  have hb := union_subset hab (H.small_closure.trans
    (closedBall_subset_ball (by norm_num : (4:ℝ)<20)))
  have hs' : side C U ∩ (A ∪ closure H.D) ⊆ A := by
    rintro x ⟨hx,hx'|hx'⟩
    · exact hx'
    · exact hs ⟨hx,hx'⟩
  obtain ⟨N,hn,hni,hnb,hns,hnd⟩ := contour C hp (ha.union H.compact)
    subset_union_left hs' isOpen_ball hb
  obtain ⟨K,hk,hf,outer⟩ := Enclosure.exists_outer hn H.p
  have hd := outer _ H.compact H.conn.closure (subset_closure H.home)
    (isClosed_closure.frontier_subset.trans (subset_union_right.trans hni))
  exact ⟨K, ⟨hk,subset_closure.trans hd⟩,
    disk_of_frontier hk.compact (hf.trans (hn.isClosed.frontier_subset.trans
      (hnb.trans ball_subset_closedBall))),
    hns.mono_left hf, hnd.mono_left hf⟩

end OAI.Geometry.PlaneColoring.Pants
