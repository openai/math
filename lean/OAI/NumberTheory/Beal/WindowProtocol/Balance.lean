module

public import OAI.NumberTheory.Beal.WindowProtocol.Fee
public import OAI.NumberTheory.Beal.WindowProtocol.RMS
public import OAI.NumberTheory.Beal.PowerPrice.Zoom
import OAI.NumberTheory.Beal.Weighted

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

private lemma entropy_trunc (B : Band) (N : ℕ) :
    log (1-ratio B) + ratio B * log (ratio B) / (1-ratio B) ≤
      ∑ j : Fin (N+1), prob B j * log (prob B j) := by
  let q := ratio B
  have hq : 0 < q := ratio_pos B
  have hq' : q < 1 := ratio_lt B
  have hp := sub_pos.mpr hq'
  change log (1-q) + q * log q / (1-q) ≤ _
  induction N with
  | zero =>
    simpa [prob] using add_nonpos (log_nonpos hp.le (by linarith))
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq.le (log_nonpos hq.le hq'.le)) hp.le)
  | succ N ih =>
    rw [Fin.sum_univ_succ, prob_zero]
    simp_rw [prob_succ, log_mul (ratio_pos _).ne' (prob_pos _ _).ne', mul_assoc, ← mul_sum,
      mul_add, sum_add_distrib]
    rw [← sum_mul, sum_prob]
    simp only [← show q = ratio B from rfl]
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) q * ih

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

section
variable [Finite X]

@[expose] public def beta (κ α : ℝ) (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :=
  κ * (α + P.rad σ i j)

public lemma shift (h T κ α : ℝ) (σ : K →+* ℂ) :
    PowerPrice.shift (P.score h T 0 0) κ α (P.radius σ) =
      P.score h T (P.discount κ) (P.beta κ α σ) := by
  funext i t
  simp only [PowerPrice.shift, score, radius, beta, discount, Pi.zero_apply]
  split <;> ring

private lemma sensor_balance (B : Band) (N : ℕ) (c d : ℝ) {κ : ℝ} (hk : 0 < κ)
    (α : ℝ) :
    κ * PowerPrice.rate α -
      (∑ j : Fin (N+1), prob B j * (κ * (α + (log (prob B j)/2 - c - d)))) ≤
        κ * (psi (ratio B) + c + d + exp (-2*α)/2) := by
  simp only [mul_left_comm _ κ, ← mul_sum]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_div, sum_prob]
  unfold psi PowerPrice.rate
  linear_combination (entropy_trunc B N) / 2

end
variable [Fintype D]

@[expose] public def dues (κ : ℝ) (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))

private def duesInf (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

open Weighted in
private lemma dues_eq {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := by
  have ht : Total (P.dues κ) (𝔼 σ, P.duesInf κ σ) := by
    simp only [duesInf, expect_sum_comm, ← mul_expect]
    refine Total.sum (fun i _ => Total.mul _ (Total.mul _ ?_))
    simpa using (total_log ((P.win i).d : K)).neg
  rw [← ht.eq, wsum, finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (by simp [dues, hc _ v hn])

variable [Finite X]

@[expose] public def offset (κ α : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * P.beta κ α σ i j

private lemma balance (σ : K →+* ℂ) {κ : ℝ} (hk : 0 < κ) (α : ℝ) :
    κ * (∑ i, P.weight i * PowerPrice.rate α) - P.offset κ α σ ≤
      κ * P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2) + P.duesInf κ σ := by
  rw [offset, fee, duesInf, mul_assoc _ _ (_ / 2), sum_mul]
  simp only [mul_sum _ _ κ, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm κ, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (sensor_balance (P.base i) N (P.win i).rms (log ‖σ (P.win i).d‖) hk α)
    (P.weight_pos i).le).trans_eq ?_
  ring

open Filter Topology

public lemma payable {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) {g : FinPlace K → ℝ} {a : ℝ}
    (h : ∀ α,
      ∑ v ∈ V, v.place.weight * (g v + P.dues κ v) ≤
        (𝔼 σ, (a - P.offset κ α σ)) + κ * ∑ i, P.weight i * PowerPrice.rate α) :
    ∑ v ∈ V, v.place.weight * g v ≤ a + κ * P.fee := by
  have ht : Tendsto
      (fun α => a + κ*P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2))
      atTop (𝓝 (a + κ*P.fee)) := by
    have ht' : Tendsto (fun α => exp (-2*α)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa using ((ht'.div_const 2).const_mul (κ * ∑ i, P.weight i)).const_add (a + κ*P.fee)
  refine ge_of_tendsto' ht fun α => ?_
  have hb := expect_le_expect (s := univ) fun σ _ => P.balance σ hk α
  rw [expect_sub_distrib, Fintype.expect_const, expect_add_distrib, Fintype.expect_const] at hb
  specialize h α
  simp_rw [mul_add, sum_add_distrib, P.dues_eq hc, expect_sub_distrib, Fintype.expect_const] at h
  linear_combination hb + h

end OAI.NumberTheory.Beal.WindowPrice.Mux
