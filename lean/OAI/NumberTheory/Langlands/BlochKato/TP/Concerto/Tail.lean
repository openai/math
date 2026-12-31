module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sum

/-! Stream tails with debit. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Concerto

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

private theorem half : (2:ℝ≥0∞)⁻¹ < 1 := by
  rw [← inv_one, ENNReal.inv_lt_inv]
  exact_mod_cast (one_lt_two : (1 : ℝ≥0) < 2)

theorem debit_fin : ∑' k, debit k ≠ ∞ := by
  simp_rw [debit,ENNReal.inv_pow,ENNReal.tsum_geometric]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt half).ne'

theorem debit_decay : Tendsto debit atTop (𝓝 0) := by
  unfold debit
  simp_rw [ENNReal.inv_pow]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one half

theorem debit_double : Tendsto (fun k => debit k * 2) atTop (𝓝 0) := by
  simp only [mul_two]
  simpa using debit_decay.add debit_decay

theorem debit_succ (k) : debit (k+1) * 2 = debit k := by
  simp_rw [debit,ENNReal.inv_pow,pow_succ,mul_assoc,
    ENNReal.inv_mul_cancel (by simp : (2:ℝ≥0∞) ≠ 0) (by simp),mul_one]

variable {E : Point} {w : ℕ → ℝ≥0} (C : Concerto E w)

theorem tune_tame {x} (u : C.Stream x) (compat : C.Compatible u)
    (h : ∀ k, u k ∈ (C.voice x k).tame) {r}
    (c : ℕ → ℝ≥0∞) (fin : ∑' k, c k ≠ ∞)
    (tail : ∀ᶠ k in atTop, (C.voice x k).fee (u k) (w k*r) ≤ c k) :
    u ∈ (C.tune x).tame := by
  rw [C.mem_tune]
  refine ⟨ACloud.pi_tame_tail _ u ?_ (r := r) c fin ?_,compat⟩
  · simpa only [ACloud.reweight_tame]
  · rw [Nat.cofinite_eq_atTop]
    exact tail
end Concerto

end OAI.NumberTheory.Langlands.BlochKato.TP
