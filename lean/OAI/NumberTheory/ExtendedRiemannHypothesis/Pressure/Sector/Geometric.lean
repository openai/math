module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Word
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Word partition sums

Stars-and-bars, and the sharp growth exponent in copy length of the cardinalities
with geometric weights. This is for evaluating the single-wire pressure.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word

open Real Filter
open scoped Topology

variable {n : ℕ}

theorem card (n d : ℕ) :
    Nat.card (Word n d) = (n + d - 1).choose d := by
  let s := (Finset.univ : Finset (Fin n))
  let e : Word n d ≃ (s.finsuppAntidiag d) :=
    { toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, by
        simp [Finset.mem_finsuppAntidiag, s]⟩
      invFun f := ⟨f.val, (Finset.mem_finsuppAntidiag.mp f.property).1⟩
      left_inv _ := ext fun i => by simp
      right_inv _ := Subtype.ext (Finsupp.ext fun i => by simp) }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]

theorem card_pos (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Word n d) := by
  rw [card]
  exact Nat.choose_pos (by omega)

theorem hasSum_card (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) :
    HasSum (fun d : ℕ => Nat.card (Word n d) * q ^ d) ((1 / (1 - q)) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [card, show ∀ d, m.succ + d - 1 = d + m from by omega, Nat.choose_symm_add]
  rw [div_pow, one_pow]
  exact hasSum_choose_mul_geometric_of_norm_lt_one m (by rwa [norm_of_nonneg hq₀])

theorem card_weight_le (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (d : ℕ) :
    Nat.card (Word n d) * q ^ d ≤ (1 / (1 - q)) ^ n :=
  le_hasSum (hasSum_card hn hq₀ hq) d (fun _ _ => by positivity)

/-- Any uniform exponential bound on sector weights bounds the partition function at
length 1. Instead of a concentration argument at `q`, sum at `x < q` (geometric damping),
then pass to the limit. -/
theorem sharp_card_weight {q B : ℝ} (hq₀ : 0 < q) (hq : q < 1) (hB : 0 < B)
    (h : ∀ n, 0 < n → ∀ d : ℕ, Nat.card (Word n d) * q ^ d ≤ B ^ n) :
    1 / (1 - q) ≤ B := by
  have hid : Tendsto (fun x => x) (𝓝[<] q) (𝓝 q) := tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto (tendsto_const_nhds.div (tendsto_const_nhds.sub hid)
    (sub_ne_zero.mpr hq.ne'))
  filter_upwards [Ioo_mem_nhdsLT hq₀] with x ⟨hx₀, hx⟩
  by_contra! hlt
  obtain ⟨m, _, hm⟩ := exists_nat_pow_near (le_max_left 1 (1 - x / q)⁻¹)
    ((one_lt_div₀ hB).mpr hlt)
  rw [div_pow, lt_div_iff₀' (by positivity)] at hm
  refine hm.not_ge (le_trans (b := B ^ (m + 1) * (1 - x / q)⁻¹) ?_ ?_)
  · have hn : 0 < m + 1 := Nat.succ_pos m
    have hs := hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hq₀).mpr hx)
    refine hasSum_le (fun d => ?_) (hasSum_card hn hx₀.le (hx.trans hq)) (hs.mul_left _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h _ hn d) (by positivity))
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hq₀.ne']
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)

/-- The least upper bound of word rates with dimension cost `r ≥ 0` and score per degree
`b < 0`. -/
theorem wire_le_iff {r b z : ℝ} (hr : 0 ≤ r) (hb : b < 0) :
    r * log (1 / (1 - exp (b / r))) ≤ z ↔
    ∀ n, 0 < n → ∀ d : ℕ, (r * log (Nat.card (Word n d)) + b * d) / n ≤ z := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, zero_add]
    constructor
    · exact fun h _ _ _ => le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hb.le (by positivity)) (by positivity)) h
    · intro h
      simpa using h 1 Nat.zero_lt_one 0
  have hq := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hb hr)
  have hpos : 0 < 1 / (1 - exp (b / r)) := one_div_pos.mpr (sub_pos.mpr hq)
  rw [← le_div_iff₀' hr, log_le_iff_le_exp hpos]
  have key (n) (hn : 0 < n) (d : ℕ) :
      (r * log (Nat.card (Word n d)) + b * d) / n ≤ z ↔
      Nat.card (Word n d) * exp (b / r) ^ d ≤ exp (z / r) ^ n := by
    have := card_pos hn d
    rw [← exp_nat_mul _ n, ← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    field_simp
  constructor
  · exact fun h n hn d => (key n hn d).mpr <| le_trans
      (card_weight_le hn (exp_pos _).le hq d) (pow_le_pow_left₀ hpos.le h n)
  · exact fun h => sharp_card_weight (exp_pos _) hq (exp_pos _)
      (fun n hn d => (key n hn d).mp (h n hn d))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
