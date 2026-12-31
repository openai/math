module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeSmooth
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# `ContDiffAt` implies `SmoothNear`

This direction of the comparison on normed spaces uses the full
Taylor-majorant estimate for cubes. No loss of one derivative.
Kept here to avoid increasing the dependencies of `Gauge.Smooth`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Extensions.ContDiffAt

set_option autoImplicit false

public section

open Filter SmoothBranching SmoothBranching.Ultra
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : ℕ} {f : E → F} {x : E}

theorem smoothNear (hf : ContDiffAt ℝ d f x) :
    Gauge.SmoothNear Gauge.ofNorm Gauge.ofNorm d f x := by
  let M (j : ℕ) := ‖iteratedFDeriv ℝ j f x‖ + 1
  have hm (j) : 0 ≤ M j := by unfold M; positivity
  have he : ∀ᶠ y in 𝓝 x, ∀ j ≤ d, ‖iteratedFDeriv ℝ j f y‖ ≤ M j :=
    (Set.finite_Iic d).eventually_all.mpr fun j hj =>
      (hf.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hj)).norm.eventually
        (ge_mem_nhds (lt_add_one _))
  obtain ⟨δ, hδ, hh⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((hf.eventually (by simp)).and he)
  refine ⟨Gauge.ofNorm_valid, Gauge.ofNorm_valid, ⟨‖x‖, le_rfl⟩, ?_⟩
  intro R
  refine ⟨δ, hδ, ∑ j ∈ Finset.range (d + 1), M j * (2 ^ d * R) ^ j / j.factorial, ?_⟩
  intro b hb y hδ' hR
  apply Gauge.box_of_N
  refine le_trans (b.N_le_of_contDiffAt (convex_closedBall x δ)
    (fun z hz => (hh hz).1.of_le (Nat.cast_le.mpr hb))
    (fun j hj z hz => (hh hz).2 _ (hj.trans hb))
    (fun _ i => Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hδ' i))) ?_
  have hr := (Gauge.ofNorm_valid.box b).nonneg hR
  have ho := b.osc_nonneg y
  have hy : b.osc y ≤ 2 ^ d * R :=
    (b.osc_le_N y).trans ((Gauge.N_of_box hR).trans (by gcongr; norm_num))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hb 1))
    (fun j _ _ => div_nonneg (mul_nonneg (hm j) (pow_nonneg ho _)) (Nat.cast_nonneg _))) ?_
  exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ho hy j) (hm j)) (Nat.cast_nonneg _)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Extensions.ContDiffAt
