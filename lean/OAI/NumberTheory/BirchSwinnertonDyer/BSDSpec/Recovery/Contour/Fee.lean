module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Book

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

def fee (a : ℕ → ℝ) (n : ℕ) := |a n| * Real.exp (-tick n/2) / (4+tick n)^3

theorem fee_nonneg (a : ℕ → ℝ) (n) : 0 ≤ fee a n := by
  have := tick_nonneg n
  unfold fee; positivity

def ticket (n : ℕ) := (4 + tick (n-1))⁻¹ - (4 + tick n)⁻¹

theorem ticket_ge (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-tick n) / (4+tick n)^2 ≤ ticket n := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have h0 : (0:ℝ) < n-1 := by linarith
  have hd : Real.exp (-tick n) ≤ tick n - tick (n-1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < (n-1 : ℝ)/n by positivity)
    rw [Real.log_div h0.ne' hn0.ne', sub_div, div_self hn0.ne', one_div] at this
    rw [tick, tick, Nat.cast_sub (by lia), Nat.cast_one, Real.exp_neg, Real.exp_log hn0]
    linarith
  have := tick_nonneg n
  have := tick_nonneg (n-1)
  rw [ticket, inv_sub_inv (by positivity) (by positivity)]
  gcongr
  · linarith [Real.exp_pos (-tick n)]
  · linarith
  · rw [sq]; gcongr; linarith [Real.exp_pos (-tick n)]

theorem ticket_nonneg (n) : 0 ≤ ticket n := by
  by_cases hn : 2 ≤ n
  · exact (ticket_ge n hn).trans' (by positivity)
  · obtain rfl|rfl : n = 0 ∨ n = 1 := by lia
    all_goals simp [ticket,tick]

theorem ticket_sum : Summable ticket ∧ (∑' n, ticket n) ≤ 1/4 := by
  have h (n) : ∑ i ∈ Finset.range n, ticket i = 1/4 - (4+tick (n-1))⁻¹ := by
    induction n with
    | zero => norm_num [tick]
    | succ n ih => rw [Finset.sum_range_succ, ih, ticket, Nat.succ_sub_one]; ring
  have hb (n) : ∑ i ∈ Finset.range n, ticket i ≤ 1/4 := by
    have := tick_nonneg (n-1)
    rw [h]; exact sub_le_self _ (by positivity)
  have hs := summable_of_sum_range_le ticket_nonneg hb
  exact ⟨hs, le_of_tendsto' hs.hasSum.tendsto_sum_nat hb⟩

def Small (a : ℕ → ℝ) := ∀ n, |a n| ≤ 2 * tick n * Real.exp (-tick n/2)

variable {a : ℕ → ℝ}

theorem Small.zero (ha : Small a) (n : ℕ) (hn : ¬ 2 ≤ n) : a n = 0 := by
  obtain rfl|rfl : n = 0 ∨ n = 1 := by lia
  · simpa [tick] using ha 0
  · simpa [tick] using ha 1

theorem Small.paid (ha : Small a) : Summable (fee a) ∧ (∑' n, fee a n) ≤ 1 := by
  have h (n) : fee a n ≤ 2 * ticket n := by
    by_cases hn : 2 ≤ n
    · have := tick_nonneg n
      calc
        _ ≤ 2 * (4+tick n) * Real.exp (-tick n/2) * Real.exp (-tick n/2) / (4+tick n)^3 := by
          unfold fee; gcongr; refine (ha n).trans ?_; gcongr; linarith
        _ = 2 * (Real.exp (-tick n) / (4+tick n)^2) := by
          rw [mul_assoc, ← Real.exp_add, add_halves]; field_simp
        _ ≤ _ := by gcongr; exact ticket_ge n hn
    · have := ticket_nonneg n
      simp [fee, ha.zero n hn]
      positivity
  have st := ticket_sum.1.mul_left 2
  have s := st.of_nonneg_of_le (fee_nonneg a) h
  refine ⟨s,(s.tsum_le_tsum h st).trans ?_⟩
  rw [tsum_mul_left]
  linarith [ticket_sum.2]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
