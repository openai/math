module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt

import OAI.NumberTheory.BSD.C05.Initial.Estimate
import OAI.NumberTheory.BSD.C05.Sep.Charge
import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open Finset
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C11.Starter

/-- A flag-selection regime. `K` is the seed bound,
`H` comes from parity estimates, `ε` is the target accuracy,
`δ` is the required input accuracy (`δ ≤ ε`).
`r` represents `√n`. -/
structure Regime (K H ε δ r : ℝ) : Prop where
  k : 1 ≤ K
  h : 0 < H
  pos : 0 < δ
  le : δ ≤ ε
  r_pos : 0 < r
  width : H * √K ≤ r / (2 * K)
  trace : δ * (K + 1) + H * √K / r ≤ ε / (32 * K^2)

variable {K H ε δ : ℝ}

/-- Choose the regime before the seed and n. -/
lemma plan (k : 1 ≤ K) (h : 0 < H) (e : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Regime K H ε δ (√n) := by
  have k0 : 0 < K := zero_lt_one.trans_le k
  let t := ε / (32 * K^2) / 2
  have t0 : 0 < t := by unfold t; positivity
  let δ := min ε (t / (K + 1))
  have δ0 : 0 < δ := by unfold δ; positivity
  have δε : δ ≤ ε := min_le_left ..
  let W := H * √K * (2 * K)
  let D := H * √K / t
  refine ⟨δ, δ0, δε, ⌈max W D ^ 2⌉₊, fun n hn => ?_⟩
  obtain ⟨hw, hd⟩ : W ≤ √n ∧ D ≤ √n :=
    max_le_iff.mp <| Real.le_sqrt_of_sq_le <|
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hr : 0 < √n := lt_of_lt_of_le (by unfold W; positivity) hw
  refine ⟨k, h, δ0, δε, hr, (le_div_iff₀ (by positivity)).mpr hw, ?_⟩
  have h₁ : δ * (K + 1) ≤ t :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have h₂ : H * √K / √n ≤ t := by
    rw [div_le_iff₀ hr, mul_comm t]
    exact (div_le_iff₀ t0).mp hd
  exact (add_le_add h₁ h₂).trans (add_halves _).le

/-- Output bound after selection. -/
def post (K : ℝ) : ℝ := 32 * K^3

lemma four_mul_le_post (k : 1 ≤ K) : 4 * K ≤ post K := by
  unfold post
  cash [one_le_pow₀ (n := 2) k]

lemma le_post (k : 1 ≤ K) : K ≤ post K :=
  le_trans (by cash) (four_mul_le_post k)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma pick
    {width bits loss : ι → ℝ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < ε)
    (bits_nn : ∀ i, 0 ≤ bits i)
    (loss_nn : ∀ i, 0 ≤ loss i)
    (width_le : ∀ i, width i ≤ a)
    (width_avg : c ≤ 𝔼 i, width i)
    (bits_avg : 𝔼 i, bits i ≤ b)
    (loss_avg : 𝔼 i, loss i ≤ c * ε / (8 * a)) :
    ∃ i, c / 2 ≤ width i ∧ bits i ≤ 8 * a * b / c ∧ loss i ≤ ε := by
  have m : 0 < ∑ _ : ι, (1 : ℝ) := by simp [Fintype.card_pos]
  have h := C05.Initial.select ha hb hc he (mass := fun _ => 1)
    (fun _ => zero_le_one) bits_nn loss_nn (by simpa using width_le) m
  simp only [sum_const, nsmul_eq_mul, mul_one] at h m
  rw [expect_eq_sum_div_card] at width_avg bits_avg loss_avg
  obtain ⟨i, _, hi⟩ := h ((le_div_iff₀ m).mp width_avg)
    ((div_le_iff₀ m).mp bits_avg) ((div_le_iff₀ m).mp loss_avg)
  exact ⟨i, hi⟩

private lemma width_calc {n r w : ℝ}
    (hn : 0 < n) (eqn : r ^ 2 = n)
    (reg : Regime K H ε δ r)
    (hw : n / K ≤ w + H * √K * r) :
    1 / (2 * K) ≤ w / n := by
  rw [le_div_iff₀ hn, one_div_mul_eq_div]
  have h₁ : H * √K * r ≤ n / (2 * K) := by
    calc
      _ ≤ (r / (2 * K)) * r :=
        mul_le_mul_of_nonneg_right reg.width reg.r_pos.le
      _ = _ := by rw [div_mul_eq_mul_div, ← sq, eqn]
  have h₂ : n / (2 * K) + n / (2 * K) = n / K := by
    ring
  exact le_of_add_le_add_right (h₂.le.trans (hw.trans (add_le_add_right h₁ w)))

private lemma loss_calc {r x y : ℝ}
    (reg : Regime K H ε δ r)
    (hx : -δ * r ≤ x) (hy : -(H * √K) ≤ y) :
    δ * K - (x + y) / r ≤ (1 / (2 * K)) * ε / (8 * (2 * K)) := by
  calc
    _ ≤ δ * K - ((-δ * r) + -(H * √K)) / r :=
      sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add hx hy) reg.r_pos.le) _
    _ = δ * (K + 1) + H * √K / r := by
      rw [add_div, mul_div_cancel_right₀ _ reg.r_pos.ne', neg_div]
      ring
    _ ≤ ε / (32 * K^2) := reg.trace
    _ = _ := by ring

/-- Select one of the sign lists. `x` is the variation h-trace;
`y` is the section d-trace; `bits` is the permutation cost. -/
lemma Regime.select {n : ℝ} (reg : Regime K H ε δ (√n))
    (width bits x y : ι → ℝ)
    (width_le : ∀ i, width i ≤ 2 * K * n)
    (width_avg : n / K ≤ (𝔼 i, width i) + H * √K * √n)
    (bits_nn : ∀ i, 0 ≤ bits i)
    (bits_avg : 𝔼 i, bits i ≤ K)
    (x_le : ∀ i, x i ≤ δ * (K * √n))
    (x_avg : -δ * √n ≤ 𝔼 i, x i)
    (y_le : ∀ i, y i ≤ 0)
    (y_avg : -(H * √K) ≤ 𝔼 i, y i) :
    ∃ i, n / post K ≤ width i ∧ bits i ≤ post K ∧
      -ε * √n ≤ x i ∧ -ε * √n ≤ y i := by
  have k : 0 < K := zero_lt_one.trans_le reg.k
  have n0 : 0 < n := Real.sqrt_pos.1 reg.r_pos
  have δ0 : 0 < δ := reg.pos
  let loss i := δ * K - (x i + y i) / √n
  have loss_nn (i) : 0 ≤ loss i := by
    unfold loss
    rw [sub_nonneg, div_le_iff₀ reg.r_pos, mul_assoc]
    exact (add_le_add (x_le i) (y_le i)).trans (add_zero _).le
  obtain ⟨i, wi, bi, li⟩ := pick (width := fun i => width i / n)
    (a := 2 * K) (c := 1 / (2 * K)) (by positivity) k (by positivity)
    (δ0.trans_le reg.le) bits_nn loss_nn
    (fun i => (div_le_iff₀ n0).mpr (width_le i))
    (by rw [← expect_div]; exact width_calc n0 (Real.sq_sqrt n0.le) reg width_avg)
    bits_avg (by
      dsimp only [loss]
      rw [expect_sub_distrib, expect_const univ_nonempty, ← expect_div, expect_add_distrib]
      exact loss_calc reg x_avg y_avg)
  unfold loss at li
  rw [sub_le_comm, le_div_iff₀ reg.r_pos] at li
  refine ⟨i, ?_, bi.trans ?_, ?_, ?_⟩
  · calc
      _ ≤ n / (4 * K) :=
        div_le_div_of_nonneg_left n0.le (by positivity) (four_mul_le_post reg.k)
      _ = (1 / (2 * K) / 2) * n := by ring
      _ ≤ _ := (le_div_iff₀ n0).mp wi
  · rw [one_div, div_inv_eq_mul]
    unfold post
    exact le_of_eq (by ring)
  · cash only [reg.r_pos, k, δ0, y_le i, li]
  · cash only [x_le i, li]

section correction

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq ι]

open EllipticRank.Inv.Palette in
omit [Nonempty ι] in
lemma signs_expect (σ : Ω → ℝ) (h : 𝔼 z, σ z = 0) :
    (𝔼 d : ι → Ω, ∑ i, σ (d i)) = 0 := by
  rw [expect_sum_comm]
  exact sum_eq_zero fun i _ => (expect_coord (X := fun _ => Ω) i σ).trans h

def weight (σ : Ω → ℝ) (d : ι → Ω) : ℝ :=
  -(∑ i, σ (d i)) / √(Fintype.card ι : ℝ)

omit [Nonempty ι] in
lemma weight_expect (σ : Ω → ℝ) (h : 𝔼 z, σ z = 0) :
    (𝔼 d : ι → Ω, weight σ d) = 0 := by
  simp_rw [weight]
  rw [← expect_div, expect_neg_distrib, signs_expect _ h, neg_zero, zero_div]

lemma weight_sq (σ : Ω → ℝ) (h : 𝔼 z, σ z = 0) (sq : ∀ z, σ z ^ 2 = 1) :
    (𝔼 d : ι → Ω, weight σ d ^ 2) = 1 := by
  have card : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [weight, div_pow, neg_sq]
  rw [← expect_div, Real.sq_sqrt card.le,
      Sep.expect_pi_sum_sq _ (fun _ => σ) (fun _ => h)]
  simp [sq]

/-- With the mean-square change bound, the correction averages to at worst
`-(H * √K)`; the potentially large constant mean cancels exactly. -/
lemma correction (hH : 0 ≤ H) (hK : 0 ≤ K)
    (σ : Ω → ℝ) (h : 𝔼 z, σ z = 0) (sq : ∀ z, σ z ^ 2 = 1)
    (x : (ι → Ω) → ℝ) (x₀ : ℝ)
    (hx : 𝔼 d, (x d - x₀)^2 ≤ H^2 * K) :
    -(H * √K) ≤ 𝔼 d, weight σ d * x d := by
  rw [neg_le]
  refine le_of_sq_le_sq ?_ (mul_nonneg hH (Real.sqrt_nonneg K))
  rw [neg_sq, mul_pow, Real.sq_sqrt hK]
  have cs := expect_mul_sq_le_sq_mul_sq univ (weight σ) (fun d => x d - x₀)
  simp_rw [mul_sub] at cs
  rw [expect_sub_distrib, ← expect_mul, weight_expect σ h, zero_mul, sub_zero,
    weight_sq σ h sq, one_mul] at cs
  exact cs.trans hx

end correction

end OAI.NumberTheory.BSD.C11.Starter
