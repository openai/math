module

public import OAI.NumberTheory.Langlands.PrimeBasic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Translated prime-square weights have only diffuse limits

Binomial coefficient estimate of P1 §27. Bound uniform over finite sums.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace OAI.NumberTheory.Langlands.Explicit

lemma log_choose_le (N M : ℕ) (hm : M ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    log (N.choose M) ≤ N * δ + M * |log δ| := by
  have h : δ^M * (N.choose M : ℝ) ≤ (δ+1)^N := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (f := fun m ↦ δ^m * (N.choose m : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hp : 0 < (N.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hh := log_le_log (by positivity) h
  rw [log_mul (by positivity) hp.ne', log_pow, log_pow] at hh
  have : log (δ+1) ≤ δ := by simpa using log_le_sub_one_of_pos (show 0 < δ+1 by positivity)
  nlinarith [neg_le_abs (log δ)]

lemma logPrime_le_choose (N M : ℕ) (hm : M ≤ N) (s : Finset Nat.Primes)
    (hs : ∀ p ∈ s, M < p.val ∧ N - M < p.val ∧ p.val ≤ N) :
    ∑ p ∈ s, logPrime p ≤ log (N.choose M) := by
  have h : ∏ p ∈ s, p.val ∣ N.choose M := by
    refine Finset.prod_dvd_of_isRelPrime
      (fun p _ q _ h ↦ Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes p.2 q.2).mpr (Subtype.val_injective.ne h))) (fun p hp ↦ ?_)
    obtain ⟨h1,h2,h3⟩ := hs p hp
    exact p.2.dvd_choose h1 h2 h3
  have hp (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.2.pos
  unfold logPrime
  rw [← log_prod (fun p _ ↦ (hp p).ne')]
  refine log_le_log (Finset.prod_pos fun p _ ↦ hp p) ?_
  exact_mod_cast Nat.le_of_dvd (Nat.choose_pos hm) h

lemma primeWeight_two (p : Nat.Primes) :
    primeWeight (p,2) = logPrime p / p.val := by
  rw [primeWeight,show -primeTime (p,2)/2 = -logPrime p by simp [primeTime]; ring,
    exp_neg,logPrime,exp_log (by exact_mod_cast p.2.pos),div_eq_mul_inv]

lemma primeWeight_two_bound {X d δ : ℝ} (hx : 2 ≤ X) (hd : d ∈ Icc 0 (1/2)) (hδ : 0 < δ)
    (s : Finset Nat.Primes) (hs : ∀ p ∈ s, (p.val : ℝ) ∈ Ioc X (X * (1+d))) :
    ∑ p ∈ s, primeWeight (p,2) ≤ 2*δ + (d+X⁻¹) * |log δ| := by
  obtain ⟨hd,hd'⟩ := hd
  have hx' : 0 < X := by linarith
  let N := ⌊X * (1+d)⌋₊
  let M := N - ⌊X⌋₊
  have hf : ⌊X⌋₊ ≤ N := Nat.floor_mono (by nlinarith)
  have hm : M ≤ N := Nat.sub_le _ _
  have hN : (N:ℝ) ≤ X * (1+d) := Nat.floor_le (by positivity)
  have hM : (M:ℝ) ≤ X*d+1 := by
    unfold M
    rw [Nat.cast_sub hf]
    linarith [Nat.lt_floor_add_one X]
  rw [← mul_le_mul_iff_right₀ hx', Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ s, logPrime p := Finset.sum_le_sum fun p hp ↦ by
      rw [primeWeight_two, ← mul_div_assoc, div_le_iff₀ (by exact_mod_cast p.2.pos),mul_comm X]
      exact mul_le_mul_of_nonneg_left (hs p hp).1.le (logPrime_pos _).le
    _ ≤ log (N.choose M) := logPrime_le_choose _ _ hm _ fun p hp ↦ by
      obtain ⟨h1,h2⟩ := hs p hp
      refine ⟨?_,?_, Nat.le_floor h2⟩
      · exact_mod_cast lt_of_le_of_lt (show (M:ℝ) ≤ X by nlinarith) h1
      · rw [Nat.sub_sub_self hf]
        exact_mod_cast lt_of_le_of_lt (Nat.floor_le hx'.le) h1
    _ ≤ _ := (log_choose_le _ _ hm hδ).trans <| by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_add X d, mul_inv_cancel₀ hx'.ne']
      gcongr
      nlinarith

lemma primeWeight_two_small (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in atTop, ∀ s : Finset Nat.Primes,
      (∀ p ∈ s, primeTime (p,2) ∈ Metric.closedBall y r) →
      ∑ p ∈ s, primeWeight (p,2) < ε := by
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun r ↦ exp (2*r)-1) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r ↦ exp (2*r)-1 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨r,hr,hsmall,hb⟩ := (eventually_mem_nhdsWithin.and
    ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (((ht.mul_const |log δ|).const_add (2*δ)).eventually
        (gt_mem_nhds (by dsimp [δ]; linarith : 2*δ + 0 * |log δ| < ε))))).exists
  let d := exp (2*r)-1
  have hb' : 2*δ + (d+0)*|log δ| < ε := by rwa [add_zero]
  change 0 < r at hr
  have hd : d ∈ Icc 0 (1/2) := ⟨sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)),hsmall.le⟩
  let X y := exp (y/2 - r)
  have hx : Tendsto X atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-r)
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)))
  refine ⟨r,hr,?_⟩
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    (((hx.inv_tendsto_atTop.const_add d).mul_const |log δ|).const_add (2*δ)).eventually
      (gt_mem_nhds hb')] with y h1 h2 s hs
  refine (primeWeight_two_bound h1 hd hδ s (fun p hp ↦ ?_)).trans_lt h2
  have h := hs p hp
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h
  norm_num [primeTime,logPrime] at h
  rw [show 1+d = exp (2*r) by unfold d; ring]
  unfold X
  rw [← exp_add, ← exp_log (show 0 < (p.val:ℝ) by exact_mod_cast p.2.pos)]
  exact ⟨exp_lt_exp.mpr (by linarith), exp_le_exp.mpr (by linarith)⟩

end OAI.NumberTheory.Langlands.Explicit
