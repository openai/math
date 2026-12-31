module

public import OAI.Analysis.Calculus.JetBounds.Basic

/-!
# Bounding individual derivatives by a Taylor norm

Passing from weighted coefficients to unweighted derivatives costs
at most k! through order k at unit weight and radius.
-/

namespace OAI.Analysis.Calculus

@[expose] public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bound all derivatives up to order k, including values. -/
def HasCkBoundOn (k : ℕ) (f : E → F) (S : Set E) (C : ℝ) : Prop :=
  ∀ x ∈ S, ContDiffAt ℝ k f x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C

namespace JetBounds

theorem JetBoundOn.hasCkBoundOn {k : ℕ} {f : E → F} {S : Set E} {A C : ℝ}
    (h : JetBoundOn k 1 1 f S A) (ha : 0 ≤ A) (e : (k.factorial : ℝ) * A ≤ C) :
    HasCkBoundOn k f S C := by
  intro x hx
  refine ⟨(h x hx).smooth, fun j hj => ?_⟩
  have high := (term_le_jetNorm hj).trans (h x hx).le
  simp only [jetWeight, max_eq_right zero_le_one, max_self,
    one_pow, Real.rpow_one, one_div] at high
  have hle : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
  exact ((inv_mul_le_iff₀ (by positivity)).mp high).trans
    ((mul_le_mul_of_nonneg_right hle ha).trans e)

end JetBounds

end

end OAI.Analysis.Calculus
