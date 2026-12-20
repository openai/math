module

public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lattice metrics; monotone convergence

Common features of rank lattices (metric like L¹) and WBT (like L²).
With metric completeness, suprema (for nonempty bounded-above sets) exist and are
limits in the monotone case; likewise for infima. Key: monotone nets are Cauchy
if bounded above (use Pythagoras along chains, looking at distances to an upper bound).

The resulting typeclass instances are not registered here; for that see the modules
`Rank` and `WBT`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter Set
open scoped Topology

/-- Metrics occurring on our lattices, weak common interface. -/
class SortMetric (L : Type*) [Lattice L] [MetricSpace L] : Prop where
  dist_sq_chain {x y z : L} : x ≤ y → y ≤ z →
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2
  dist_inf_right_le (x y z : L) : dist (x ⊓ z) (y ⊓ z) ≤ dist x y
  dist_sup_right_le (x y z : L) : dist (x ⊔ z) (y ⊔ z) ≤ dist x y

export SortMetric (dist_sq_chain dist_inf_right_le dist_sup_right_le)

variable {L : Type*} [Lattice L] [MetricSpace L] [SortMetric L]

lemma dist_inf_left_le (x y z : L) : dist (x ⊓ y) (x ⊓ z) ≤ dist y z := by
  rw [inf_comm x, inf_comm x]
  exact dist_inf_right_le ..

lemma dist_inf_le (x y z w : L) : dist (x ⊓ y) (z ⊓ w) ≤ dist x z + dist y w :=
  (dist_triangle _ (z ⊓ y) _).trans (add_le_add (dist_inf_right_le ..) (dist_inf_left_le ..))

lemma lipschitz_inf : LipschitzWith 2 (Function.uncurry (fun x y : L => x ⊓ y)) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_inf_right_le (L := L) x y z
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_inf_left_le z x y

lemma dist_sup_left_le (x y z : L) : dist (x ⊔ y) (x ⊔ z) ≤ dist y z := by
  rw [sup_comm x, sup_comm x]
  exact dist_sup_right_le ..

lemma dist_sup_le (x y z w : L) : dist (x ⊔ y) (z ⊔ w) ≤ dist x z + dist y w :=
  (dist_triangle _ (z ⊔ y) _).trans (add_le_add (dist_sup_right_le ..) (dist_sup_left_le ..))

lemma lipschitz_sup : LipschitzWith 2 (Function.uncurry (fun x y : L => x ⊔ y)) := by
  rw [← one_add_one_eq_two]
  apply LipschitzWith.uncurry
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_sup_right_le (L := L) x y z
  · exact fun z => .of_dist_le_mul fun x y => by simpa using dist_sup_left_le z x y

lemma dist_mono_left {x y z : L} (hx : x ≤ y) (hy : y ≤ z) : dist x y ≤ dist x z :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_chain hx hy))

lemma dist_mono_right {x y z : L} (hx : x ≤ y) (hy : y ≤ z) : dist y z ≤ dist x z :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_chain hx hy))

namespace SortMetric

lemma topo : TopologicalLattice L where
  continuous_inf := lipschitz_inf.continuous
  continuous_sup := lipschitz_sup.continuous

lemma closed : OrderClosedTopology L := by
  constructor
  simp_rw [← inf_eq_left]
  exact isClosed_eq lipschitz_inf.continuous continuous_fst

instance : SortMetric Lᵒᵈ where
  dist_sq_chain {x y z} hx hy := by
    rw [dist_comm x, dist_comm y z, dist_comm x, add_comm]
    exact dist_sq_chain (L := L) hy hx
  dist_inf_right_le := dist_sup_right_le (L := L)
  dist_sup_right_le := dist_inf_right_le (L := L)

lemma cauchy {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)]
    {f : ι → L} (hf : Monotone f) (hb : BddAbove (range f)) : CauchySeq f := by
  obtain ⟨b, hb⟩ := hb
  have : Nonempty ι := nonempty_of_neBot atTop
  let g i := dist (f i) b ^ 2
  have lo (i) : sInf (range g) ≤ g i :=
    csInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact sq_nonneg _⟩ (mem_range_self _)
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (range_nonempty g)
    (lt_add_of_pos_right _ (pow_pos (half_pos hε) 2))
  refine ⟨Metric.ball (f i) (ε / 2), mem_map.mpr ?_, ?_⟩
  · exact mem_of_superset (mem_atTop i) fun j hij => by
      rw [mem_preimage, Metric.mem_ball, dist_comm]
      apply (sq_lt_sq₀ dist_nonneg (half_pos hε).le).mp
      have d : dist (f i) (f j) ^ 2 + g j ≤ g i :=
        dist_sq_chain (hf hij) (hb (mem_range_self _))
      linarith [lo j]
  · intro x hx y hy
    exact dist_triangle_right x y (f i) |>.trans_lt (by
      simpa using add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))

variable [CompleteSpace L]

lemma supConvergence : SupConvergenceClass L := by
  constructor
  intro a s h
  rcases (atTop : Filter s).eq_or_neBot with hn | hn
  · simp [hn]
  have := closed (L := L)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy (f := Subtype.val (p := (· ∈ s))) (fun _ _ => id) (by simpa using h.bddAbove))
  have hx' : IsLUB s x := by
    constructor
    · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, hy⟩ : s))
    · exact fun y hy => le_of_tendsto' hx fun i => hy i.2
  rwa [h.unique hx']

lemma infConvergence : InfConvergenceClass L :=
  letI : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›
  ⟨(supConvergence (L := Lᵒᵈ)).tendsto_coe_atTop_isLUB⟩

lemma exists_lub (s : Set L) (ne : s.Nonempty) (bd : BddAbove s) : ∃ x, IsLUB s x := by
  have := closed (L := L)
  let t := lowerBounds (upperBounds s)
  have st : s ⊆ t := fun _ hx _ hu => hu hx
  have : Nonempty t := (ne.mono st).to_subtype
  have : IsDirectedOrder t :=
    ⟨fun x y => ⟨⟨x.1 ⊔ y.1, fun u hu => sup_le (x.2 hu) (y.2 hu)⟩,
      show x.1 ≤ _ from le_sup_left, show y.1 ≤ _ from le_sup_right⟩⟩
  have hb : BddAbove (range (Subtype.val : t → L)) := by
    obtain ⟨b, h⟩ := bd
    exact ⟨b, by rintro _ ⟨x, rfl⟩; exact x.2 h⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy (f := (Subtype.val : t → L)) (fun _ _ => id) hb)
  refine ⟨x, ?_, ?_⟩
  · exact fun y hy => ge_of_tendsto hx (eventually_ge_atTop (⟨y, st hy⟩ : t))
  · exact fun y hy => le_of_tendsto' hx fun i => i.2 hy

lemma exists_glb (s : Set L) (ne : s.Nonempty) (bd : BddBelow s) : ∃ x, IsGLB s x :=
  letI : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›
  exists_lub (L := Lᵒᵈ) s ne bd

open Classical in
abbrev cond [Nonempty L] : ConditionallyCompleteLattice L where
  toLattice := inferInstance
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_csSup s ne bd := epsilon_spec (exists_lub s ne bd)
  isGLB_csInf s ne bd := epsilon_spec (exists_glb s ne bd)

open Classical in
abbrev complete [BoundedOrder L] : CompleteLattice L where
  toLattice := inferInstance
  toBoundedOrder := inferInstance
  sSup s := epsilon (IsLUB s)
  sInf s := epsilon (IsGLB s)
  isLUB_sSup s := epsilon_spec (by
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨_, isLUB_empty⟩
    · exact exists_lub s h (OrderTop.bddAbove _))
  isGLB_sInf s := epsilon_spec (by
    rcases s.eq_empty_or_nonempty with h | h
    · subst s; exact ⟨_, isGLB_empty⟩
    · exact exists_glb s h (OrderBot.bddBelow _))

end OAI.NumberTheory.HeckeWeil.AR.SortMetric
