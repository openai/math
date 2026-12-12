import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
A smooth function separates disjoint closed sets on a σ-compact Hausdorff manifold, taking constant
values on neighborhoods of both sets.
-/

/-! ## Buffered cutoff in germs -/

namespace OAI.Geometry.Manifold

open scoped ContDiff _root_.Topology _root_.Manifold
open Set Real Filter
noncomputable section

theorem exists_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] {s t : Set M}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = 0) ∧ (∀ x ∈ t, ∀ᶠ y in 𝓝 x, f y = 1) := by
  obtain ⟨f, h, _, u, v⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed I (n := ⊤) hs ht hd
  refine ⟨(smoothTransition ∘ fun z => (3 : ℝ)*z-1) ∘ f,
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).comp_contMDiff h,
    fun x => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro x e
    have r : f x < 1/3 := by rw [(u x).mp e]; norm_num
    filter_upwards [h.continuous.continuousAt.eventually (gt_mem_nhds r)] with y j
    exact smoothTransition.zero_of_nonpos
      (show 3*f y-1 ≤ 0 by linarith [show f y < 1/3 from j])
  · intro x e
    have r : 2/3 < f x := by rw [(v x).mp e]; norm_num
    filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds r)] with y j
    exact smoothTransition.one_of_one_le
      (show 1 ≤ 3*f y-1 by linarith [show 2/3 < f y from j])

end

end OAI.Geometry.Manifold
