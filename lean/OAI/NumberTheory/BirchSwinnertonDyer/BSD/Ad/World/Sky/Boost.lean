module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Cut

/-!
Distance tests far below the seam. For high-exponent propagation, amplify a
faint periodic test on a long digit block by holomorphic comparison (F.8). To
minimize width loss, split into N radix factors: each factor names one digit, so
its log-growth coefficient is only (one block size)(one radix size), instead of
quadratic in block size. See `Translate.lean` and
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/Ad/Phase/Cyclic/Cyclic.lean`.

Here: optimize the block size.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
open _root_.Filter Filter Labels

private theorem pick (N : ℕ) {a k : ℝ} (ha : 0 < a) (hk : a ≤ k) :
    ∃ p : ℕ, 2^(N*p) * ((2^p:ℕ):ℝ) * a ≤ k ∧
      N / ((N:ℝ)+1) * (Real.log k - Real.log a) ≤
        ↑(N*p)*Real.log 2 + N * Real.log 2 := by
  let t := (Real.log k - Real.log a)/((N+1)*Real.log 2)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Real.log_le_log ha hk)) (by positivity)
  let p := ⌊t⌋₊
  refine ⟨p, ?_, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (ha.trans_le hk)]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) ha.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_mul]
    have h := (le_div_iff₀ (by positivity)).mp (Nat.floor_le ht)
    change (p:ℝ) * _ ≤ _ at h
    linarith
  · have h := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one t)
    change _ < ((p:ℝ)+1) * _ at h
    rw [Nat.cast_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linear_combination (N:ℝ) * h.le


theorem boost_bound (S : World) (hs : HasSpecial S) (α : Type) [Fintype α] (d N : ℕ) :
    ∀ᶠ n in atTop, ∀ x : S.Sky (Labels (window α n)), x.Lower 0 →
      Nat.card α * (N / ((N:ℝ)+1) * (Real.log S.k - Real.log (d+1))) ≤
        (dist x (S.stepBand .unit (window α n) (-d)) +
          2 * (N * ∑ i, (x.test (fun a => frac _ a i) + 9 + 24)))^2 +
        Nat.card α * (N * Real.log 2) := by
  rcases le_total (S.k:ℝ) ((d:ℝ)+1) with h|h
  · exact Eventually.of_forall fun _ _ _ =>
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (Real.log_le_log S.k_pos h)))).trans (by positivity)
  obtain ⟨p,hp,hℓ⟩ := pick N (by positivity) h
  filter_upwards [eventually_ge_atTop (d + N*p)] with n hn x hx
  let D : DigitCut α := ⟨d, fun _ => N*p, n, fun _ => hn⟩
  have hd := D.dist_amp hx hs (b:=2^p) (N:=N) (by positivity)
    (fun _ => by simp [D, mul_comm N, pow_mul]) (fun _ => hp)
  refine (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans ?_
  rw [mul_add]
  apply add_le_add_left
  rw [← Real.sq_sqrt (show 0 ≤ (Nat.card α:ℝ) * (↑(N*p)*Real.log 2) by positivity)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
    rw [← mul_assoc]
    simpa only [D.bits_eq, D, DigitCut.toll, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card] using hd) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
