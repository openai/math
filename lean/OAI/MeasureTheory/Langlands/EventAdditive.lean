module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Additive event functions small on small events
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology Set

variable {S : Type*} [MeasurableSpace S] {G : Type*} [AddCommGroup G]

structure EventAdditive (f : Set S → G) : Prop where
  union {E F} : MeasurableSet E → MeasurableSet F → Disjoint E F → f (E ∪ F) = f E + f F

namespace EventAdditive

variable {f : Set S → G} (h : EventAdditive f)
include h

theorem empty : f ∅ = 0 := by
  simpa using h.union .empty .empty (disjoint_empty _)

theorem finset {ι : Type*} (t : Finset ι) {E : ι → Set S}
    (hm : ∀ i ∈ t, MeasurableSet (E i)) (hd : Set.PairwiseDisjoint ↑t E) :
    f (⋃ i ∈ t, E i) = ∑ i ∈ t, f (E i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [h.empty]
  | @insert a t ha ih =>
    simp only [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem ha] at hd
    simp only [Finset.forall_mem_insert] at hm
    rw [Finset.set_biUnion_insert, h.union hm.1 (t.measurableSet_biUnion hm.2), ih hm.2 hd.1,
      Finset.sum_insert ha]
    simp only [disjoint_iUnion_right]
    exact hd.2


variable [TopologicalSpace G] [IsTopologicalAddGroup G]

theorem hasSum {ι : Type*} [Countable ι] (μ : Measure S) [IsFiniteMeasure μ]
    (small : ∀ {U : Finset ι → Set S}, (∀ᶠ t in atTop, MeasurableSet (U t)) →
      Tendsto (fun t => μ.real (U t)) atTop (𝓝 0) →
      Tendsto (fun t => f (U t)) atTop (𝓝 0))
    {E : ι → Set S} (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Function.onFun Disjoint E)) :
    HasSum (fun i => f (E i)) (f (⋃ i, E i)) := by
  classical
  let v (t : Finset ι) := ⋃ i ∈ t, E i
  let u := ⋃ i, E i
  have mv t : MeasurableSet (v t) := t.measurableSet_biUnion (fun i _ => hm i)
  have mu : MeasurableSet u := .iUnion hm
  have sub t : v t ⊆ u := iUnion₂_subset (fun i _ => subset_iUnion E i)
  have lim : Tendsto (μ ∘ v) atTop (𝓝 (μ u)) := by
    have eq : u = ⋃ t, v t :=
      subset_antisymm (iUnion_subset fun i =>
        (show E i ⊆ v {i} by simp [v]).trans (subset_iUnion _ _))
        (iUnion_subset sub)
    rw [eq]
    exact tendsto_measure_iUnion_atTop fun _ _ le => biUnion_subset_biUnion_left le
  have lm : Tendsto (fun t => μ.real (u \ v t)) atTop (𝓝 0) := by
    simp_rw [show ∀ t, μ.real (u \ v t) = μ.real u - μ.real (v t) from
      fun t => measureReal_sdiff (sub t) (mv t) (measure_ne_top _ _)]
    rw [← sub_self (μ.real u)]
    exact tendsto_const_nhds.sub ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim)

  change Tendsto (fun t : Finset ι => ∑ i ∈ t, f (E i)) atTop (𝓝 (f u))
  rw [← sub_zero (f u)]
  refine (tendsto_const_nhds.sub (small (.of_forall fun t => mu.diff (mv t)) lm)).congr ?_
  intro t
  rw [← h.finset t (fun i _ => hm i) (fun _ _ _ _ d => hd d)]
  have ht := h.union (mv t) (mu.diff (mv t)) disjoint_sdiff_self_right
  rw [union_sdiff_cancel (sub t)] at ht
  rw [sub_eq_iff_eq_add]
  exact ht

end EventAdditive
end OAI.MeasureTheory.Langlands
