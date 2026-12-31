module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Lane
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SmoothStep

/-!
# Smoothing with exponential budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Lane

open Real

local notation "w" => cone (1/4)

def small (K n : ℕ) (r : ℕ → ℝ) (j : ℕ) :=
  min (r j) (exp (-402*L n) * r (j+K))

variable {r : ℕ → ℝ}

theorem lower (hr : Good r) (K n j : ℕ) : exp (-402*L n) * r j ≤ small K n r j :=
  le_min (mul_le_of_le_one_left (hr.nonneg j)
    (exp_le_one_iff.mpr (by linarith [pos n])))
    (mul_le_mul_of_nonneg_left (hr.mono (by omega)) (exp_pos _).le)

theorem small_nn (hr : Good r) (K n j : ℕ) : 0 ≤ small K n r j :=
  le_trans (mul_nonneg (exp_pos _).le (hr.nonneg _)) (lower hr K n j)

theorem Good.scale (hr : Good r) {a : ℝ} (ha : 0 ≤ a) : Good (fun j => a * r j) :=
  ⟨fun _ => mul_nonneg ha (hr.nonneg _), fun _ _ h =>
    mul_le_mul_of_nonneg_left (hr.mono h) ha⟩

private theorem meet {a b C : ℝ} {j : ℕ} {f : ℝ → ℝ}
    (ha : JetBound w j f (C*a)) (hb : JetBound w j f (C*b)) :
    JetBound w j f (C * min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem split (k : ℕ) :
    ∃ K : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n r, Good r → ∀ f, Holds f r →
      ∃ g : ℝ → ℝ, (∀ j, JetBound w (j+k) g (M * exp (L n) * r j)) ∧
        Holds (f-g) (fun j => M * small K n r j) := by
  let K := 402 * (k+1)
  obtain ⟨M,hM,step⟩ := SmoothStep.works k K
  refine ⟨K,1+M,by positivity,fun n r hr f hf => ?_⟩
  let t := L n / (k+1:ℝ)
  have ht : 0 ≤ t := div_nonneg (pos _) (by positivity)
  have e : t * (k+1:ℝ) = L n := div_mul_cancel₀ _ (by positivity)
  obtain ⟨u,hu⟩ := step (exp (-t)) (exp_pos _) (exp_le_one_iff.mpr (by linarith))
  refine ⟨u f,fun j => (hu.gain (hf j)).weaken ?_, fun j => meet ?_ ?_⟩
  · have := hr.nonneg j
    rw [exp_neg, inv_inv, ← exp_nat_mul]
    gcongr <;> linarith
  · exact ((hf j).sub (hu.basic (hf j))).weaken (le_of_eq (by ring))
  · apply (hu.error (hf (j+K))).weaken
    have := hr.nonneg (j+K)
    rw [← exp_nat_mul, show (K:ℝ)*-t = -402 * L n by
      unfold K; push_cast; rw [← e]; ring, mul_assoc]
    gcongr
    linarith

end Lane

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
