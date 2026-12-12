module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Schwarz estimate from zeros in a smaller disk -/

public section

namespace OAI.Analysis

open Metric Real

/-- Each additional zero in the inner disk improves the norm bound there
by a factor of at least two. -/
lemma norm_le_half_pow_of_zeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {p : ℕ → ℂ} (hi : Function.Injective p) (hp : ∀ j, ‖p j‖ ≤ R/8)
    (k : ℕ) {f : ℂ → E} (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ sphere 0 R, ‖f z‖ ≤ M)
    (hz : ∀ j : ℕ, j < k → f (p j) = 0)
    {a : ℂ} (ha : ‖a‖ ≤ R/8) : ‖f a‖ ≤ M * (1/2)^k := by
  induction k generalizing M f with
  | zero =>
    rw [pow_zero,mul_one]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
      ⟨hf, by simpa using hf.continuousOn⟩ (by rwa [frontier_closedBall _ hR.ne'])
      (subset_closure (mem_closedBall_zero_iff.mpr (by linarith)))
  | succ k ih =>
    have nk := hp k
    have eq (z) : (z - (p k)) • dslope f (p k) z = f z := by
      rw [sub_smul_dslope,hz _ (Nat.lt_succ_self k),sub_zero]
    have bound : ‖dslope f (p k) a‖ ≤ M / (R/2) * (1/2)^k := by
      refine ih (by positivity) ((Complex.differentiableOn_dslope
        (closedBall_mem_nhds_of_mem (by rw [mem_ball_zero_iff]; linarith))).mpr hf) ?_ ?_
      · intro z h
        rw [le_div_iff₀' (by positivity)]
        have h' := hb z h
        rw [← eq,norm_smul] at h'
        apply le_trans _ h'
        gcongr
        rw [mem_sphere_zero_iff_norm] at h
        linarith [norm_sub_norm_le z (p k)]
      · intro j hj
        apply (smul_eq_zero.mp ((eq (p j)).trans (hz j (by omega)))).resolve_left
        exact sub_ne_zero.mpr (hi.ne hj.ne)
    rw [← eq a,norm_smul]
    calc
      _ ≤ R/4 * (M / (R/2) * (1/2)^k) := mul_le_mul
        (by linarith [norm_sub_le a (p k)]) bound (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp; ring

end OAI.Analysis
