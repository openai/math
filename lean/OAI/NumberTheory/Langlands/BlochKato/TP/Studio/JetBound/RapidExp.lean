module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidTools
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponential jets and the mean value theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

theorem JetBound.exponential (a : ℝ) (j : ℕ) :
    JetBound (fun t => -(a*t)) j (fun t => exp (a*t)) ((max 1 |a|)^j) := by
  refine ⟨by fun_prop, fun {k} hk x => ?_⟩
  rw [iteratedDeriv_exp_const_mul]
  beta_reduce
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_left_comm,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) k).trans
    (pow_le_pow_right₀ (le_max_left ..) hk)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

theorem JetBound.lip {C : ℝ} (h : JetBound 0 1 f C) (x y : ℝ) :
    ‖f x - f y‖ ≤ C * |x-y| := by
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h.smooth.differentiable (by simp) z) ?_ (Set.mem_univ y) (Set.mem_univ x)
  intro z _
  simpa using h.est le_rfl z

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
