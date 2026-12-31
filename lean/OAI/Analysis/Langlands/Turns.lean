module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Which turns meet an interval?
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open Set

variable {P a b u : ℝ}

/-- Turns `n` with `u + n * P` in the interval `(a,b]`, for `P > 0`. -/
def turns (P a b u : ℝ) : Finset ℤ :=
  .Ioc ⌊(a - u) / P⌋ ⌊(b - u) / P⌋

lemma mem_turns (h : 0 < P) {n : ℤ} :
    n ∈ turns P a b u ↔ u + n * P ∈ Ioc a b := by
  rw [turns, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ h, le_div_iff₀ h,
    mem_Ioc]
  exact and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

lemma turns_card (h : 0 < P) (a u : ℝ) (m : ℕ) :
    (turns P a (a + m * P) u).card = m := by
  have e : a + m * P - u = a - u + m * P := by ring
  rw [turns, Int.card_Ioc, e, add_div, mul_div_cancel_right₀ _ h.ne', Int.floor_add_natCast,
    add_sub_cancel_left, Int.toNat_natCast]

lemma turns_card_le (h : 0 < P) (u : ℝ) {m : ℕ} (le : b - a ≤ m * P) :
    (turns P a b u).card ≤ m := by
  nth_rw 1 [← turns_card h a u m]
  refine Finset.card_le_card fun n hn => ?_
  rw [mem_turns h, mem_Ioc] at *
  exact ⟨hn.left, by linarith⟩

lemma turns_bound (h : 0 < P) (a b x z : ℝ) :
    ∃ s : Finset ℤ, ∀ u ∈ Icc x z, turns P a b u ⊆ s := by
  refine ⟨turns P (a-z) (b-x) 0, ?_⟩
  rintro u ⟨_,_⟩ n hn
  rw [mem_turns h, mem_Ioc] at hn ⊢
  constructor <;> linarith

lemma turns_card_le_one (h : 0 < P) (u : ℝ) (le : b - a ≤ P) :
    (turns P a b u).card ≤ 1 := turns_card_le h u (by simpa using le)

lemma turns_singleton (h : 0 < P) (a u : ℝ) :
    ∃ n, turns P a (a + P) u = {n} :=
  Finset.card_eq_one.mp (by simpa using turns_card h a u 1)

end OAI.Analysis.Langlands
