module

public import OAI.NumberTheory.Beal.Residue
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section
noncomputable section

open NumberField Module

namespace OAI.NumberTheory.Beal.ModO

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]

/-- Norm loss bound for an integral basis. -/
def repConstant (b : Basis ι ℤ (𝓞 K)) : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖

theorem repConstant_nonneg (b : Basis ι ℤ (𝓞 K)) : 0 ≤ repConstant b := by
  unfold repConstant
  positivity

theorem norm_le (b : Basis ι ℤ (𝓞 K)) (x : 𝓞 K) (σ : K →+* ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, |(b.equivFun x i : ℝ)| ≤ M) :
    ‖σ x‖ ≤ repConstant b * M := by
  trans (∑ i, ‖σ (b i)‖) * M
  · rw [← b.sum_repr x, Finset.sum_mul]
    simp only [map_sum]
    refine norm_sum_le_of_le _ (fun i _ => ?_)
    simp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (b i)‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)) hM

theorem norm_rep_le {n : ℕ} [NeZero n] (b : Basis ι ℤ (𝓞 K))
    (x : ModO K n) (σ : K →+* ℂ) :
    ‖σ (rep b x)‖ ≤ repConstant b * n := by
  refine norm_le _ _ _ (Nat.cast_nonneg _) (fun i => ?_)
  obtain ⟨h₁, h₂⟩ := rep_bound b x i
  rw [abs_of_nonneg (Int.cast_nonneg h₁)]
  exact_mod_cast h₂.le

end OAI.NumberTheory.Beal.ModO
