module

public import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.VectorCalculus.Identities
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Cutting off a uniform stream (Papers II, V) -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.VectorCalculus

open Filter Metric
open scoped NormEstimates.FastNormed FastVector ContDiff Topology

/-- Solenoidal test field equal to `v` inside a prescribed radius. -/
public theorem cut_stream (v : R3) {r : ℝ} (hr : 0 < r) :
    ∃ e : R3 → R3, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧ coordDivergence e = 0 ∧
      ∀ x ∈ ball 0 r, e x = v := by
  let b : ContDiffBump (0 : R3) := ⟨r, r + 1, hr, lt_add_one _⟩
  let a (x : R3) := b x • ((1 / 2 : ℝ) • cross v x)
  have ha : ContDiff ℝ ∞ a := b.contDiff.smul ((contDiff_cross contDiff_const contDiff_id).const_smul _)
  have hc : HasCompactSupport a := b.hasCompactSupport.smul_right
  refine ⟨curl a, contDiff_diffOp (hf := ha) curl_op (by simp), hasCompactSupport_diffOp (hf := hc) curl_op,
    funext fun _ ↦ coordDivergence_curl (ha.contDiffAt.of_le (by decide)), fun x hx ↦ ?_⟩
  have he : a =ᶠ[𝓝 x] (fun y ↦ (1 / 2 : ℝ) • cross v y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    dsimp only [a]
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  have hid : curl (fun y ↦ cross v y) x = (2 : ℝ) • v := curl_position v x
  rw [curl_op.congr he, curl_op.const_smul, hid, smul_smul]
  norm_num

end OAI.Analysis.VectorCalculus
