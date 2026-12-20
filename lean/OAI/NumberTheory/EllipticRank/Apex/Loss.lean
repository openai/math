module
public import OAI.NumberTheory.EllipticRank.Apex.Register
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valuation

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Reg

open Real Finset OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData Filter

variable {K : Type} [Field K] [CharZero K]
  (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (k : ℝ) (hk : 0 ≤ k)

private def charge (n : ℕ) := - k * log (v (n : K))

private lemma charge_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    charge v k (m*n) = charge v k m + charge v k n := by
  unfold charge
  rw [Nat.cast_mul, map_mul,
    log_mul (v.pos (Nat.cast_ne_zero.mpr hm.ne')).ne' (v.pos (Nat.cast_ne_zero.mpr hn.ne')).ne',
    mul_add]

private lemma charge_prod {I : Type} (u : Finset I) (f : I → ℕ) (hf : ∀ i, 0 < f i) :
    charge v k (∏ i ∈ u, f i) = ∑ i ∈ u, charge v k (f i) := by
  induction u using Finset.cons_induction with
  | empty => simp [charge]
  | cons i u _ ih =>
    rw [prod_cons, charge_mul _ _ (hf i) (prod_pos (fun _ _ => hf _)), ih, sum_cons]

private lemma small_mul {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∃ δ : ℝ, 0 < δ ∧ C * δ ≤ ε :=
  ⟨ε / (|C|+1), by positivity,
    (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))⟩

include hv hk

omit [CharZero K] in
private lemma slope {ε : ℝ} (hε : 0 < ε) :
    ∃ a B : ℝ, ∀ n : ℕ, 0 ≤ a*n - charge v k n.factorial ∧
      a*n - charge v k n.factorial ≤ ε*n + B := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ v p < 1
  · obtain ⟨p, hp, low⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    let C := charge v k p
    have c : 0 ≤ C := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk)
      (log_nonpos (v.nonneg _) low.le)
    obtain ⟨δ, pos, le⟩ := small_mul hε C
    refine ⟨C / (p-1), C * (2/δ), fun n => ?_⟩
    rw [show C / (p-1) * n - charge v k n.factorial = C * defect p n by
      unfold defect C charge
      rw [av_natCast hv low n.factorial_ne_zero, log_pow]
      ring]
    refine ⟨mul_nonneg c (defect_nonneg _), (mul_le_mul_of_nonneg_left (defect_le δ pos n) c).trans ?_⟩
    rw [mul_add, ← mul_assoc]
    gcongr

  · push Not at h
    refine ⟨0, 0, fun n => ?_⟩
    have u : v n.factorial = 1 := by
      rw [← Nat.prod_factorization_pow_eq_self n.factorial_ne_zero, Finsupp.prod,
        Nat.support_factorization, Nat.cast_prod, v.map_prod]
      exact prod_eq_one fun p hp => by
        rw [Nat.cast_pow, map_pow,
          le_antisymm (hv.apply_natCast_le_one (by simp) (map_one _)) (h p (Nat.mem_primeFactors.mp hp).1), one_pow]
    simp only [charge, u, log_one, mul_zero, sub_zero, zero_mul, add_zero]
    exact ⟨le_rfl, by positivity⟩

/-- Multinomial valuation: linear main terms cancel, sum defect estimates. -/
private lemma parts_loss {δ : ℝ} (pos : 0 < δ) :
    ∃ B : ℝ, ∀ {I : Type} [Fintype I] {n} (p : Parts I n),
      charge v k (Nat.multinomial univ p) ≤ δ*n + Fintype.card I * B := by
  obtain ⟨a, B, h⟩ := slope v hv k hk pos
  refine ⟨B, ?_⟩
  intro I _ n p
  have e := congrArg (charge v k) (Nat.multinomial_spec univ p)
  rw [charge_mul _ _ (prod_pos (fun _ _ => Nat.factorial_pos _)) (Nat.multinomial_pos ..),
    charge_prod _ _ _ _ (fun _ => Nat.factorial_pos _), p.total] at e
  have le := sum_le_sum fun i (_ : i ∈ univ) => (h (p i)).2
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, ← Nat.cast_sum, p.total] at le
  linarith [(h n).1]

/-- Uniformly as temperature increases, for the softened valuation
the loss is little-oh of the number of copies, when each average degree per
copy is O(temperature). -/
lemma eventually_loss {σ : Type} [Fintype σ] (M : σ → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ w : AbsoluteValue K ℝ,
      (∀ x, log (w x) = k * log (v x) / t) →
      ∀ {I : Type} [Fintype I] {D : σ → ℕ},
      (∀ s, (D s : ℝ) ≤ M s * t * Fintype.card I) →
      ∀ m : Reg I D, exp (-(ε * Fintype.card I)) ≤ w m.mult := by
  obtain ⟨δ, pos, le⟩ := small_mul (half_pos hε) (∑ s, M s)
  obtain ⟨B, h⟩ := parts_loss v hv k hk pos
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop ((Fintype.card σ * B) / (ε/2))] with t tp ht
  intro w lw I _ D high m
  rw [← le_log_iff_exp_le (w.pos (Nat.cast_ne_zero.mpr m.mult_pos.ne')),
    lw, le_div_iff₀ tp, neg_mul, neg_le, ← neg_mul]
  change charge v k m.mult ≤ _
  rw [Reg.mult, charge_prod _ _ _ _ (fun _ => Nat.multinomial_pos ..)]
  apply (sum_le_sum fun s _ =>
    (h (m s)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (high s) pos.le) _)).trans
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, ← sum_mul]
  have n := Nat.cast_nonneg (α := ℝ) (Fintype.card I)
  linarith only [mul_le_mul_of_nonneg_right le (mul_nonneg tp.le n),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hε)).mp ht) n]

end Reg
end OAI.NumberTheory.EllipticRank.Apex
