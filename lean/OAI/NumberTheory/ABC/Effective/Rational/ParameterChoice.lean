module

public import OAI.NumberTheory.ABC.Effective.Statement
public import OAI.NumberTheory.ABC.Effective.Rational.Case
import OAI.NumberTheory.ABC.Rational.Deduction

noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Rational

open Real ABC.Rational

private lemma half_log : 1 / 2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma log_pow2 (n : ℕ) : (n : ℝ) / 2 ≤ log ((2 ^ n : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg n)

private lemma length {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ s : ℕ, 10 ^ 10 ≤ s ∧ 40 ≤ η / 100 * log s ∧ s ^ 7 ≤ wittLength η := by
  let e := ⌈8000 / η⌉₊
  have elo : 8000 / η ≤ e := Nat.le_ceil _
  have ehi : (e : ℝ) ≤ 8000 / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨2 ^ e, ?_, ?_, ?_⟩
  · have h : 34 ≤ e := by
      have h' : (34 : ℝ) ≤ 8000 / η := (le_div_iff₀ hη).mpr (by linarith only [hη'])
      exact_mod_cast h'.trans elo
    exact (by decide : 10 ^ 10 ≤ 2 ^ 34).trans (pow_le_pow_right₀ (by decide) h)
  · calc
      _ ≤ η / 100 * (e / 2) := by linarith only [(div_le_iff₀ hη).mp elo]
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_pow2 _) (by positivity)
  · have h : (e : ℝ) * 7 ≤ 64000 / η := by
      apply (le_div_iff₀ hη).mpr
      have := mul_le_mul_of_nonneg_right ehi hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
      linarith only [this, hη']
    rw [← pow_mul]
    unfold wittLength
    apply pow_le_pow_right₀ (by decide)
    exact_mod_cast h.trans (Nat.le_ceil _)

private lemma digit {s : ℕ} {η : ℝ} (hs : 10 ^ 10 ≤ s) (hfit : s ^ 7 ≤ wittLength η) :
    ∃ k : ℕ, (∃ l : ℕ, k = 2 ^ l) ∧ exp ((s : ℝ) ^ 300) ≤ k ∧
      k ^ 10001 ≤ digitCount η := by
  refine ⟨2 ^ (s ^ 301), ⟨_, rfl⟩, ?_, ?_⟩
  · apply (le_log_iff_exp_le (by positivity)).mp
    refine le_trans ?_ (log_pow2 _)
    rw [Nat.cast_pow, pow_succ (s : ℝ) 300, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (by decide : 2 ≤ 10 ^ 10).trans hs
  · rw [← pow_mul]
    unfold digitCount
    apply pow_le_pow_right₀ (by decide)
    calc
      _ ≤ s ^ 301 * s :=
        Nat.mul_le_mul_left _ ((by decide : 10001 ≤ 10 ^ 10).trans hs)
      _ = s ^ (301 + 1) := (pow_succ s 301).symm
      _ ≤ (s ^ 7) ^ 50 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ ((by decide : 1 ≤ 10 ^ 10).trans hs) (by decide)
      _ ≤ _ := Nat.pow_le_pow_left hfit _

private lemma height_root {η H : ℝ} {k : ℕ} (hk : 2000 ≤ (k : ℝ))
    (hfit : k ^ 10001 ≤ digitCount η) (hH : (heightThreshold η : ℝ) ≤ H) :
    ∃ X : ℝ, exp ((k : ℝ) ^ 10000) ≤ X ∧ H = X ^ 1000 := by
  have hstar : (0 : ℝ) < heightThreshold η := by unfold heightThreshold; positivity
  have fit3 : k ^ 10001 ≤ digitCount η ^ 3 :=
    hfit.trans (Nat.le_self_pow (by decide) _)
  have bound : (k : ℝ) ^ 10001 / 2 ≤ log H := by
    refine le_trans ?_ (log_le_log hstar hH)
    refine le_trans ?_ (log_pow2 _)
    rw [← Nat.cast_pow]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr fit3) (by norm_num)
  refine ⟨exp (log H / 1000), exp_le_exp.mpr ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    refine le_trans ?_ bound
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_assoc, pow_succ (k : ℝ) 10000]
    exact mul_le_mul_of_nonneg_left ((by norm_num : (1000 : ℝ) * 2 ≤ 2000).trans hk)
      (by positivity)
  · rw [← exp_nat_mul, Nat.cast_ofNat,
      show (1000 : ℝ) * (log H / 1000) = log H by ring, exp_log (hstar.trans_le hH)]

/-!
Use q=s^3·⌈H³⌉ so the scale for probes is
T=k^6·⌈H³⌉.
-/

private lemma degree {s : ℕ} (k : ℕ) {H : ℝ}
    (hs : 2 ≤ (s : ℝ)) (h : (s : ℝ) ^ 4 ≤ H) :
    ∃ q T : ℕ, H ^ 3 ≤ q ∧ (q : ℝ) ≤ H ^ 4 ∧
      (T : ℝ) = 1 / (s : ℝ) ^ 3 * (k : ℝ) ^ 6 * q := by
  let n := ⌈H ^ 3⌉₊
  have s1 : 1 ≤ (s : ℝ) := by linarith only [hs]
  have H1 : 1 ≤ H := (one_le_pow₀ s1).trans h
  have H3 := one_le_pow₀ (n := 3) H1
  have hn : (n : ℝ) ≤ 2 * H ^ 3 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans H3)).le.trans (by linarith only [H3])
  refine ⟨s ^ 3 * n, k ^ 6 * n, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ s1))
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (s : ℝ) ^ 3 * (s * H ^ 3) :=
        mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_right hs (zero_le_one.trans H3)))
          (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_succ, pow_succ' H 3]
        exact mul_le_mul_of_nonneg_right h (zero_le_one.trans H3)
  · have : (s : ℝ) ≠ 0 := (zero_lt_one.trans_le s1).ne'
    push_cast
    field_simp

/-- A violation of `LogRadicalBound` yields a target `Case`. -/
public lemma log_radical_bound_of_no_exception (h : Case → False) : LogRadicalBound := by
  intro η hη hi a b c ha hb hadd cop
  obtain ⟨t, rfl, ab⟩ := reorder ha hb hadd cop
  rw [← ab]
  change (heightThreshold η : ℝ) ≤ t.H → (1 - η) * t.H < t.R
  intro Hstar
  by_contra! low
  obtain ⟨s, hs₀, init, hsFit⟩ := length hη (by linarith only [hi])
  obtain ⟨k, ki, hk, hkFit⟩ := digit hs₀ hsFit

  have hs : 10 ^ 10 ≤ (s : ℝ) := by exact_mod_cast hs₀
  have hs' : 1 ≤ (s : ℝ) := by linarith only [hs]
  have he (x : ℝ) : x ≤ exp x :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)
  have s4 : (s : ℝ) ^ 4 ≤ k :=
    (pow_le_pow_right₀ hs' (by decide : 4 ≤ 300)).trans ((he _).trans hk)
  have kbig : 2000 ≤ (k : ℝ) :=
    (by linarith only [hs] : 2000 ≤ (s : ℝ)).trans
      ((le_self_pow₀ hs' (by decide : 4 ≠ 0)).trans s4)

  obtain ⟨X, hX, hH⟩ := height_root kbig hkFit Hstar
  have k1 : 1 ≤ (k : ℝ) := by linarith only [kbig]
  have kX : (k : ℝ) ≤ X :=
    (le_self_pow₀ k1 (by decide : 10000 ≠ 0)).trans ((he _).trans hX)
  have XH : X ≤ t.H := hH.symm ▸ le_self_pow₀ (k1.trans kX) (by decide)
  obtain ⟨q, T, qlo, qhi, teq⟩ :=
    degree k (by linarith only [hs]) (s4.trans (kX.trans XH))
  exact h
    { toParams := ⟨s, k, t.H, X, q, T, hs, ki, hk, hX, hH, qlo, qhi, teq⟩
      ε := η / 100
      t := t
      εpos := by positivity
      εle := by linarith only [hi]
      init := init
      H_target := rfl
      deficit := by rwa [show 100 * (η / 100) = η by ring] }

end OAI.NumberTheory.ABC.Effective.Rational
