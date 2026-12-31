module
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal



variable {n : ℕ}

/-- Chain readout without a fixed lattice, convenient in families. -/
def tally (s : Fin n → ℝ) (a : Fin (n+1) → ℝ) :=
  ∑ i, s i * (a i.succ - a i.castSucc)

variable (s : Fin n → ℝ) (a b : Fin (n+1) → ℝ)

@[simp] lemma tally_zero : tally s (fun _ => 0) = 0 := by simp [tally]

lemma tally_add : tally s (fun i => a i + b i) = tally s a + tally s b := by
  simp only [tally, add_sub_add_comm, mul_add, Finset.sum_add_distrib]

lemma tally_mul (c : ℝ) : tally s (fun i => c * a i) = c * tally s a := by
  simp only [tally, ← mul_sub, mul_left_comm _ c, Finset.mul_sum]

lemma sum_tally {I : Type*} [Fintype I] (a : I → Fin (n+1) → ℝ) :
    ∑ i, tally s (a i) = tally s (fun k => ∑ i, a i k) := by
  simp only [tally, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma tally_empty (s : Fin 0 → ℝ) (a : Fin 1 → ℝ) : tally s a = 0 := by simp [tally]

lemma tally_parts (s : Fin (n+1) → ℝ) (a : Fin (n+1+1) → ℝ) :
    tally s a =
    (∑ i : Fin n, (s i.castSucc - s i.succ) * a i.castSucc.succ) +
      (s (Fin.last _) * a (Fin.last _) - s 0 * a 0) := by
  simp only [tally, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i : Fin (n+1) => s i * a i.castSucc)]
  simp only [Fin.succ_last, Fin.castSucc_zero, Fin.succ_castSucc]
  rw [add_comm (s 0 * _) _, add_sub_add_comm]

variable {s a b}

lemma tally_gap_nonneg {s : Fin (n+1) → ℝ} (hs : Antitone s) (i : Fin n) :
    0 ≤ s i.castSucc - s i.succ := sub_nonneg.mpr <| hs (Nat.le_succ _)

lemma tally_mono (hs : Antitone s) (h₀ : a 0 = b 0) (h₁ : a (Fin.last _) = b (Fin.last _))
    (h : ∀ i, a i ≤ b i) : tally s a ≤ tally s b := by
  cases n with
  | zero => simp [tally_empty]
  | succ n =>
    rw [tally_parts, tally_parts, h₀, h₁]
    exact add_le_add (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h _) (tally_gap_nonneg hs i)) le_rfl

lemma tally_nonpos (hs : Antitone s) (h₀ : a 0 = 0) (h₁ : a (Fin.last _) = 0)
    (h : ∀ i, a i ≤ 0) : tally s a ≤ 0 :=
  (tally_mono (b := fun _ => 0) hs h₀ h₁ h).trans_eq (tally_zero s)

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
