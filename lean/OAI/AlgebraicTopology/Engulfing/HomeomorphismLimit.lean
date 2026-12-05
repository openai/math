module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.IsLocalHomeomorph

namespace OAI

@[expose] public section

namespace AlgebraicTopology.Engulfing
open Set Filter Topology Function Metric
variable {E X : Type*} [MetricSpace E] [Zero E] [TopologicalSpace X]

/-- Given a series of charts stable on successively larger balls and covering `X`
on those balls, `X` is a topological disk. This is enough for the stabilizing
induction ending the Engulfing step. -/
theorem homeoOfSeries (f : ℕ → E → X) (hf : ∀ n, IsOpenEmbedding (f n))
    (r : ℕ → ℝ) (u : Monotone r) (t : Tendsto r atTop atTop)
    (s : ∀ n, EqOn (f n) (f (n+1)) (ball 0 (r n)))
    (cover : (⋃ n, (f n) '' ball 0 (r n)) = univ) :
    Nonempty (X ≃ₜ E) := by
  have someBall (x : E) : ∃ n, x ∈ ball (0 : E) (r n) :=
    (t.eventually (eventually_gt_atTop (dist x 0))).exists
  choose N hN using someBall
  let F x := f (N x) x
  have stable {x : E} {i j : ℕ} (hij : i ≤ j) (hi : x ∈ ball 0 (r i)) :
      f i x = f j x := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ih.trans (s j ((ball_subset_ball (u hj)) hi))
  have val (n : ℕ) : EqOn F (f n) (ball 0 (r n)) := fun x hx ↦
    (stable (le_max_left (N x) n) (hN x)).trans ((stable (le_max_right _ _) hx).symm)
  have bij : Bijective F := by
    constructor
    · intro x y h
      apply (hf (max (N x) (N y))).injective
      rw [← val _ (ball_subset_ball (u (le_max_right _ _)) (hN y)), ← val _
        (ball_subset_ball (u (le_max_left _ _)) (hN x))]
      exact h
    · intro x
      obtain ⟨n, v, hv, rfl⟩ := mem_iUnion.mp (show x ∈ ⋃ n, _ from cover ▸ mem_univ _)
      exact ⟨v, val _ hv⟩
  have nh (x : E) : (𝓝 x).map F = 𝓝 (F x) := by
    have e : F =ᶠ[𝓝 x] f (N x) := Filter.mem_of_superset (isOpen_ball.mem_nhds (hN x))
      fun y hy ↦ val _ hy
    rw [map_congr e, IsLocalHomeomorph.map_nhds_eq (hf _).isLocalHomeomorph x, val _ (hN x)]
  exact ⟨((Equiv.ofBijective F bij).toHomeomorphOfContinuousOpen
    (continuous_iff_continuousAt.mpr (fun x ↦ (nh x).le))
      (IsOpenMap.of_nhds_le (fun x ↦ (nh x).ge))).symm⟩

end AlgebraicTopology.Engulfing

end

end OAI
