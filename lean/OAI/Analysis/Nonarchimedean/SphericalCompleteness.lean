module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.IsLUB

/-!
# Spherically complete ultrametric spaces

An ultrametric space is *spherically complete* if every nest of closed balls has
nonempty intersection. We define this condition with sequences (enough over rank one),
and show it implies ordinary completeness.
-/

public section

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

/-- Predicate expressing spherical completeness of an ultrametric space. Equivalently,
every nonempty nested family of nonempty closed balls has nonempty intersection. We state
the countable version with strictly decreasing radii; see `exists_dist_le`. -/
class SphericallyComplete (E : Type*) [PseudoMetricSpace E] : Prop where
  exists_seq (c : ℕ → E) (r : ℕ → ℝ) (hr : StrictAnti r)
    (h : ∀ i j : ℕ, i ≤ j → dist (c i) (c j) ≤ r i) :
    ∃ x, ∀ i, dist x (c i) ≤ r i

namespace SphericallyComplete

variable {E : Type*} [PseudoMetricSpace E] [SphericallyComplete E]

instance (priority := 50) : CompleteSpace E := by
  obtain ⟨r, hr, hr₀, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  apply Metric.complete_of_convergent_controlled_sequences r hr₀
  intro c hc
  obtain ⟨x, hx⟩ := exists_seq c r hr (fun i j hij ↦ (hc i i j le_rfl hij).le)
  refine ⟨x, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  exact (hr'.eventually (gt_mem_nhds hε)).mono fun i hi ↦ by
    rw [dist_comm]
    exact (hx i).trans_lt hi

/-- Any compatible nonempty family of closed balls has nonempty intersection. -/
theorem exists_dist_le [IsUltrametricDist E]
    {ι : Type*} [Nonempty ι] (c : ι → E) (r : ι → ℝ)
    (h : ∀ i j, dist (c i) (c j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) ≤ r i := by
  have hb : BddBelow (Set.range r) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa using h i i
  by_cases hmin : sInf (Set.range r) ∈ Set.range r
  · obtain ⟨i, hi⟩ := hmin
    exact ⟨c i, fun j ↦ (h i j).trans
      (max_le (hi.le.trans (csInf_le hb ⟨j, rfl⟩)) le_rfl)⟩
  obtain ⟨b, hanti, -, ht, hmem⟩ :=
    (isGLB_csInf (Set.range_nonempty r) hb).exists_seq_strictAnti_tendsto_of_notMem
      hmin (Set.range_nonempty r)
  choose u hu using hmem
  have H (i j : ℕ) (hij : i ≤ j) : dist (c <| u i) (c <| u j) ≤ b i := by
    simpa only [hu, max_eq_left (hanti.antitone hij)] using h (u i) (u j)
  obtain ⟨x, hx⟩ := exists_seq (c ∘ u) b hanti H
  refine ⟨x, fun i ↦ ?_⟩
  have hlt := lt_of_le_of_ne (csInf_le hb ⟨i, rfl⟩) (fun e ↦ hmin ⟨i, e.symm⟩)
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
  have hj' : b j ≤ r i := le_of_lt hj
  refine (dist_triangle_max x (c (u j)) _).trans ?_
  exact max_le ((hx j).trans hj') ((h _ _).trans (max_le ((hu j).le.trans hj') le_rfl))

/-- A nonempty spherically complete subset admits best approximations. -/
theorem exists_best_approximation {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    [IsUltrametricDist E] [Nonempty E]
    {f : E → X} (hf : Isometry f) (x : X) :
    ∃ e, ∀ a, dist x (f e) ≤ dist x (f a) := by
  have hc (a b : E) : dist a b ≤ max (dist x (f a)) (dist x (f b)) := by
    rw [← hf.dist_eq, dist_comm x (f a)]
    exact dist_triangle_max _ _ _
  obtain ⟨e, he⟩ := exists_dist_le id (fun a ↦ dist x (f a)) hc
  refine ⟨e, fun a ↦ (dist_triangle_max x (f a) _).trans (max_le le_rfl ?_)⟩
  rw [hf.dist_eq, dist_comm a e]
  exact he a

end SphericallyComplete

end OAI.Analysis.Nonarchimedean
