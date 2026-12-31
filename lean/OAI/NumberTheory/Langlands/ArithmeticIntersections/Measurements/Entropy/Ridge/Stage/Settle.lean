module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage.Purchase

/-!
# Settling the charges

Combine the coins bound with tail and leading terms.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

open Finset
open Real (exp log)

variable (p : Stage)

private theorem booked_le : p.booked ≤ p.g * log p.N + p.q := by
  have hp := p.δ0
  have e : exp p.δ ≤ 2 := (Real.le_log_iff_exp_le (by norm_num)).mp
    (by linarith [p.short, p.ℓ0])
  have sm : exp p.δ - 1 ≤ 2*p.δ := by
    have ee : exp p.δ * exp (-p.δ) = 1 := by rw [← Real.exp_add]; simp
    linear_combination
      exp p.δ * Real.add_one_le_exp (-p.δ) + ee + p.δ*e
  have sr : 2*p.I*p.δ ≤ 1 := le_trans
    (mul_le_mul_of_nonneg_right (by linarith [p.I0, p.s0]) hp.le) p.precision
  have := p.W0
  unfold booked
  linear_combination log p.N * sm + (2*p.δ)*p.Wle + (p.q:ℝ)*sr

private def w := log (1 + 2*(p.J:ℝ)^2)

private theorem tipA : p.s * p.d * p.w ≤ p.q := by
  have := p.J0
  have j : (1:ℝ) ≤ p.J := by exact_mod_cast p.hJ
  have hm : p.w ≤ 10*(1 + log p.J) := by
    calc
      _ ≤ log (3*(p.J:ℝ)^2) := Real.log_le_log (by positivity)
        (by linarith [one_le_pow₀ (n:=2) j])

      _ ≤ _ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
        linarith [log_side p.hJ, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have := p.d0
  have := p.s0
  linear_combination (p.s*p.d)*hm + p.overhead

private theorem tipB : p.s * (p.K / 2^p.J) ≤ p.q := by
  have := p.d0
  have := p.s0
  have := p.ℓ0
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold K
  have : 0 ≤ p.s*p.q*p.ℓ := by positivity
  linear_combination (p.s*p.d)*p.Wle + (p.q:ℝ)*p.tail + this

private def after (j : ℕ) :=
  p.R * p.I * p.q *
    (p.d * p.w / (2*p.α j*p.M) + p.K / (2*p.z (p.J^2)))

private theorem after_le {j} (hj : j < p.J) :
    p.a / p.q * p.α j ^ 2 * p.after j ≤ 4*p.q / (2*p.M) := by
  have := p.q0
  have := p.α0 j
  have := p.M0
  have := p.ha
  have := p.R0
  have := p.I0
  have := p.d0
  have a : 0 ≤ p.w := Real.log_nonneg (by simp)
  have k : 0 ≤ p.K :=
    K_nonneg p.hd (by linarith [p.δ0, p.short]) p.hN p.dvd
  let f := p.a * p.R * p.I
  have fa : f*p.α j ≤ 2*p.s := calc
    _ ≤ f*4 := by unfold f; gcongr; exact (alpha_lt_two hj).le.trans (by norm_num)

    _ ≤ _ := by unfold f; linear_combination 2*p.sRI
  have fb : f*p.α j^2 ≤ 2*p.s := by
    unfold f
    linear_combination (p.a*p.R*p.I)*p.α_sq_le hj + 2*p.sRI
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = f*p.α j * (p.d*p.w) + f*p.α j^2 * (p.K / 2^p.J) := by
      rw [after, p.z_end]
      unfold f
      field_simp
    _ ≤ _ := by
      linear_combination (p.d*p.w)*fa + (p.K / 2^p.J)*fb + 2*p.tipA + 2*p.tipB

private def row (Y : ℕ → ℕ → Report) (j : ℕ) :=
  p.α j ^ 2 * charge p.d p.R p.I p.ℓ p.M p.J p.q p.N Y j

private theorem row_sum (Y : ℕ → ℕ → Report) {j} (hj : j < p.J)
    (hy : ∀ i, p.Reimbursed j i (Y j i)) :
    p.a / p.q * p.row Y j ≤ (p.g * log p.N + 5*p.q) / (2*p.M) +
      ∑ i ∈ Ico j (p.J^2), p.coin j i := by
  let s := Ico j (p.J^2)
  have buy := sum_le_sum (fun i (_ : i ∈ s) => (hy i).2)
  have telesc : (∑ i ∈ s, (1/p.z i - 1/p.z (i+1))) ≤ 1/p.z j := by
    have h : j ≤ p.J^2 := by nlinarith
    apply le_of_eq_of_le (b := 1/p.z j - 1/p.z (p.J^2))
    · rw [← neg_sub (1/p.z (p.J^2)), ← sum_Ico_sub (fun i => 1/p.z i) h, ← sum_neg_distrib]
      simp only [neg_sub, s]
    exact sub_le_self _ (one_div_nonneg.mpr (p.z0 _).le)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div] at buy
  have := p.α0 j
  have := p.M0
  have := p.booked_nonneg
  have eq : p.α j * p.booked * ((1/p.z j)/2) = p.booked / (2*p.M) := by
    rw [show p.z j = p.M * p.α j from rfl]
    field_simp
  change p.a / p.q * (p.α j ^ 2 *
    ((∑ i ∈ s, p.bill i (Y j i) * p.weight i (i+1)) + p.after j)) ≤ _
  linear_combination buy + (p.α j * p.booked / 2)*telesc + eq +
    p.booked_le / (2*p.M) + p.after_le hj

private theorem bonus :
    5 + 4*10^5 * p.H / p.ℓ ≤ p.g * (10^7*p.H) / p.ℓ^2 := by
  have := p.ℓ0
  have := p.H0
  rw [sq, ← div_div]
  have h : 5*p.ℓ + 4*10^5*p.H ≤ 10^7*p.H/2 := by
    linarith [p.ℓ_hi, p.hH]
  rw [add_div_eq_mul_add_div _ _ p.ℓ0.ne']
  apply div_le_div_of_nonneg_right _ p.ℓ0.le
  rw [le_div_iff₀ p.ℓ0]
  linear_combination p.ℓ*h + (10^7*p.H)*p.g_lower


theorem settle : ∃ Y,
    Choice p.S.pack p.a p.b p.M p.J p.q p.N Y ∧
    (∑ j ∈ range p.J, alpha p.J j ^ 2 * charge p.d p.R p.I p.ℓ p.M p.J p.q p.N Y j) ≤
      p.J / (2*p.M) * p.q * (1/p.a - 1/p.b) *
        (log p.N + 10^7*p.H*p.q/p.ℓ^2) := by
  choose! Y hy using p.buy
  refine ⟨Y, fun j hj i _ => (hy j i hj).1, ?_⟩
  have h := sum_le_sum (fun j (hj : j ∈ range p.J) =>
    p.row_sum Y (mem_range.mp hj) (fun i => hy j i (mem_range.mp hj)))
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (div_pos p.ha p.q0)
  have := p.q0
  have := p.M0
  refine le_trans h (le_trans (add_le_add le_rfl p.coin_sum) ?_)
  rw [show p.a / p.q * (p.J / (2*p.M) * p.q * (1/p.a - 1/p.b) * _) =
    p.J / (2*p.M) * p.g * (log p.N + 10^7*p.H*p.q/p.ℓ^2) from ?_]
  · unfold toll
    linear_combination (p.J/(2*p.M)*p.q)*p.bonus
  · unfold g
    rw [div_mul_eq_mul_div, div_eq_iff p.q0.ne']
    ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage
