module

public import OAI.DifferentialTopology.Handles.Meridians

/-! Compact neighborhoods supporting meridians and their behavior under changes of the sheet. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma TrivialForAllTransports.compact {X : Type}[TopologicalSpace X] {U : Set X}
    {p : timeParameter → X}
    (m : ContinuousInto p U) (l : p 1 = p 0) (d : TrivialForAllTransports U p) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧ TrivialForAllTransports K p := by
 obtain ⟨f, c, rfl⟩ := exists_circle_factorization m.continuous l
 have b : TrivialBoundaryTransport U (f ∘ sphereIsometry circleIsometry) := by
    refine ⟨⟨c.comp (continuous_iff_continuousAt.mpr fun _ => (smoothAt_sphereIsometry _ _).continuousAt),?_⟩, d⟩
    intro t
    obtain ⟨_, rfl⟩ := parametrizeCircle_surj t
    exact m.mapsInto _
 obtain ⟨_, k, u, a⟩ := b.exists_compact_support
 exact ⟨_, k, u, a.trivialTransport⟩

variable {V W A K U : Set complexTwoSpace} {x : complexTwoSpace}

/-- A compact support for a meridian contained in the ambient open set. -/
structure MeridianSupport (V W : Set complexTwoSpace) (x : complexTwoSpace)
    (K : Set complexTwoSpace) : Prop where
 regularPoint : RegularSheetPoint W x
 containsPoint : x ∈ K
 compact : IsCompact K
 inessentialNeighborhood : HasInessentialNeighborhood V K
 intersectionSubset : K ∩ W ⊆ {x}
 killsMeridian : KillsLocalMeridian W K x

lemma exists_transverseMarker_of_trivialMeridian (g : HasTrivialMeridian A W x) (o : IsOpen A)
  {N : Set complexTwoSpace} (n : N ∈ 𝓝 x) :
   ∃ μ S p, TransverseMarker (A\W) μ x S p ∧ DefiningSubmersion (A\W) μ x ∧ S ⊆ N ∩ A ∧ TrivialForAllTransports (A\W) p := by
 obtain ⟨M, y, t, s⟩ := g.1.exhibit (o.mem_nhds g.2.1) (inter_mem n (o.mem_nhds g.2.1))
 have a : x ∉ A\W := fun h => h.2 g.1.mem_support
 obtain ⟨μ, b⟩ := t.definingSubmersion y a
 obtain ⟨_, _, l, d⟩ := b.exists_transverse_square (localDim_complexTwoSpace x) (t.isOpen.mem_nhds y)
 exact ⟨_, _, _, l, b, d.trans s,
   fun _ h => t.trivialHolonomy h y a (g.2.2 h) (l.continuousInto.mono (inter_subset_inter_right _ d)) l.loop.symm⟩

lemma KillsLocalMeridian.of_inter {P : Set complexTwoSpace}
   (a :∀ T, IsOpen T → K ⊆ T → T ⊆ P → ∃ N ∈ 𝓝 x, HasInessentialNeighborhood (T\W) (N\W))
   (i : K ⊆ P) (o : IsOpen P) :
    KillsLocalMeridian W K x := by
 intro T h l
 obtain ⟨_, j, w⟩ := a _ (h.inter o) (subset_inter l i) inter_subset_right
 exact ⟨_, j, w.mono Subset.rfl (sdiff_subset_sdiff_left inter_subset_left)⟩

lemma small_proper
    {X : Type}[TopologicalSpace X] {V U W : Set X}
    (p : IsOpen (V\W)) (s : IsOpen U) (t : U ⊆ V) : IsOpen (U\W) := by
   convert s.inter p; grind

lemma HasTrivialMeridian.exists_meridianSupport
    (g : HasTrivialMeridian A W x) (t : A ⊆ V) (o : IsOpen A) (u : IsOpen (A\W))
    (w : InessentialIn V A) :
    ∃ K ⊆ A, MeridianSupport V W x K := by
 obtain ⟨μ, S, p, d, m, i, a⟩ := exists_transverseMarker_of_trivialMeridian g o (o.mem_nhds g.2.1)
 obtain ⟨K, c, l, b⟩ := a.compact (d.continuousInto.mono inter_subset_left) d.loop
 have e : S ∪ K ⊆ A := union_subset (i.trans inter_subset_left) (l.trans sdiff_subset)
 refine ⟨_, e,
    g.1, Or.inl d.containsCenter, d.compact.union c, ⟨_, o, e, t, w⟩,?_, KillsLocalMeridian.of_inter ?_ e o⟩
 · rintro y ⟨(h|h), z⟩
   · exact not_not.mp fun j => (d.puncturedSubset ⟨h, j⟩).2 z
   exact ((l h).2 z).elim

 intro Q h v q
 have n := h.mem_nhds (v (Or.inl d.containsCenter))
 have r : DefiningSubmersion (Q\W) μ x := by
    refine ⟨m.smoothAt, m.surjectiveDifferential, m.zero,?_⟩
    filter_upwards[m.exterior_iff, n] with _ e t
    exact Iff.trans (not_congr ((and_iff_right t).trans (and_iff_right (q t)).symm)) e
 apply HasTrivialMeridian.exists_inessential_neighborhood _ h (small_proper u h q)
 exact ⟨g.1, v (Or.inl d.containsCenter), fun z => d.transportRelation (Q\W) (fun _ t => ⟨v (Or.inl t.1), (d.puncturedSubset t).2⟩)
     r z <| b _ (z.restrict (fun _ t => ⟨v (Or.inr t), (l t).2⟩))⟩

lemma KillsLocalMeridian.trivialMeridian
   (f : KillsLocalMeridian W K x)
   (s : RegularSheetPoint W x)
   (o : IsOpen A) (v : x ∈ A) (k : K ⊆ A) :
    HasTrivialMeridian A W x := by
  obtain ⟨L, n, _, _, u, _, q⟩ := f _ o k
  exact ⟨s, v, fun h => ⟨_, n,
     fun {_} i => q _ h (i.mono (fun _ l => u ⟨l.2, l.1.2⟩))⟩⟩
lemma MeridianSupport.trivialMeridian (t : MeridianSupport V W x K) (o : IsOpen A) (i : K ⊆ A) :
    HasTrivialMeridian A W x :=
   t.killsMeridian.trivialMeridian t.regularPoint o (i t.containsPoint) i

lemma KillsLocalMeridian.congrNear
   (f : KillsLocalMeridian W K x) (k : x ∈ K)
   (h : AgreeNear K W U) :
   KillsLocalMeridian U K x := by
 obtain ⟨P, w, r, j⟩ := mem_nhdsSet_iff_exists.mp (mem_nhdsSet_iff_forall.mpr h)
 intro T o m
 obtain ⟨N, n, l⟩ := f (P ∩ T) (w.inter o) (subset_inter r m)
 exact ⟨N ∩ P, inter_mem n (w.mem_nhds <| r k), l.mono
    (fun _ t => ⟨t.1.1, mt ((j t.1.2).mpr) t.2⟩)
    (fun _ t => ⟨t.1.2, mt ((j t.1.1).mp) t.2⟩)⟩

lemma MeridianSupport.transfer
    (d : MeridianSupport V W x K)
    (a : AgreeNear K W U) : MeridianSupport V U x K :=
   ⟨d.regularPoint.congrNear (a _ d.containsPoint), d.containsPoint, d.compact, d.inessentialNeighborhood,
     fun _ y => d.intersectionSubset ⟨y.1, (a _ y.1).self_of_nhds.mp y.2⟩, d.killsMeridian.congrNear d.containsPoint a⟩

lemma MeridianSupport.union_inessential {L : Set complexTwoSpace}
   (d : MeridianSupport V W x K)
   (a : L ⊆ W) (c : IsCompact L) (u : HasInessentialNeighborhood V L) :
    HasInessentialNeighborhood V (L ∪ K) := by
 refine HasInessentialNeighborhood.union c d.compact (Subsingleton.isPreconnected ?_) u d.inessentialNeighborhood
 exact subsingleton_singleton.anti (fun _ m => d.intersectionSubset ⟨m.2, a m.1⟩)

lemma HasInessentialNeighborhood.local
   (a : HasInessentialNeighborhood V K) (o : IsOpen A) (v : K ⊆ A) :
   ∃ N ⊆ A, IsOpen N ∧ K ⊆ N ∧ N ⊆ V ∧ InessentialIn V N := by
  obtain ⟨R, w, i, u, j⟩ := a
  exact ⟨_, inter_subset_left, o.inter w, subset_inter v i, inter_subset_right.trans u,
        j.restrict Subset.rfl inter_subset_right⟩

/-- Existence of a meridian support within the prescribed subset. -/
def HasMeridianSupportIn (V W A : Set complexTwoSpace) (x : complexTwoSpace) :
    Prop :=∃ K ⊆ A, MeridianSupport V W x K

lemma HasMeridianSupportIn.propagate_pathConnected {L : Set complexTwoSpace}
    (o : IsOpen A) (p : IsOpen (V\W))
    (t : HasMeridianSupportIn V W A x)
    (l : L ⊆ A) (g : L ⊆ regularLocus W) (c : IsCompact L) (u : HasInessentialNeighborhood V L)
    (h:IsPreconnected L)(i:x∈L):
    ∀y∈L,HasMeridianSupportIn V W A y:=by
 obtain ⟨K, m, k⟩ := t
 obtain ⟨N, n, a, b, v, e⟩ := (k.union_inessential (g.trans regularLocus_sub) c u).local o
    (union_subset l m)
 intro y r
 obtain ⟨_, z, w⟩ := ((k.trivialMeridian a (subset_union_right.trans b)).propagate_connected a h
    (subset_inter (subset_union_left.trans b) g) i y r).exists_meridianSupport v a (small_proper p a v) e
 exact ⟨_, z.trans n, w⟩

end DifferentialTopology.Handles

end

end

end OAI
