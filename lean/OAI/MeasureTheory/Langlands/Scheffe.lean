module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence with varying bound
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace OAI.MeasureTheory.Langlands

variable {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} [l.IsCountablyGenerated]

lemma tendsto_integral_variable_bound
    {F : ι → α → E} {f : α → E} {G : ι → α → ℝ} {g : α → ℝ}
    (iF : ∀ i, Integrable (F i) μ) (if' : Integrable f μ)
    (iG : ∀ i, Integrable (G i) μ) (ig : Integrable g μ)
    (hFG : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ G i x)
    (hF : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (f x)))
    (hG : ∀ᵐ x ∂μ, Tendsto (fun i ↦ G i x) l (𝓝 (g x)))
    (hGi : Tendsto (fun i ↦ ∫ x, G i x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun i ↦ ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  let H i x := G i x + ‖f x‖ - ‖F i x - f x‖
  let h x := g x + ‖f x‖
  have iH i : Integrable (H i) μ :=
    ((iG i).add if'.norm).sub ((iF i).sub if').norm
  have ih : Integrable h μ := ig.add if'.norm
  have hlim : Tendsto (fun i ↦ ∫ x, min (H i x) (h x) ∂μ) l (𝓝 (∫ x, h x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun i ↦ ((iH i).inf ih).1) ?_ ih.abs ?_
    · filter_upwards [hFG] with i hi
      filter_upwards [hi] with x hx
      have hx0 : 0 ≤ H i x := sub_nonneg.mpr ((norm_sub_le _ _).trans (by gcongr))
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_min ((neg_nonpos_of_nonneg (abs_nonneg _)).trans hx0)
        (neg_abs_le _), (min_le_right ..).trans (le_abs_self _)⟩
    · filter_upwards [hF,hG] with x hf hg
      have ht : Tendsto (fun i ↦ H i x) l (𝓝 (h x)) := by
        simpa using (hg.add_const ‖f x‖).sub (hf.sub_const (f x)).norm
      simpa using ht.min (tendsto_const_nhds (x := h x))
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (hGi.add_const (∫ x, ‖f x‖ ∂μ)).sub hlim
  rw [← integral_add ig if'.norm, show (fun x ↦ g x + ‖f x‖) = h from rfl, sub_self] at ht
  refine squeeze_zero (fun i ↦ dist_nonneg) (fun i ↦ ?_) ht
  rw [dist_eq_norm, ← integral_sub (iF i) if', ← integral_add (iG i) if'.norm]
  refine (norm_integral_le_integral_norm _).trans (le_sub_comm.mp ?_)
  refine le_trans ?_ (integral_sub ((iG i).add if'.norm) ((iF i).sub if').norm).le
  exact integral_mono ((iH i).inf ih) (iH i) inf_le_left

end OAI.MeasureTheory.Langlands
