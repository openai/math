import OAI.NumberTheory.Beal.ReducedPowers
import OAI.NumberTheory.Beal.Cyclic.DegreeSix
import OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
import OAI.NumberTheory.Beal.Cyclic.RationalBounds
import OAI.NumberTheory.Beal.Klein.HeightExclusion
import OAI.NumberTheory.Beal.Mordell.Descent
import OAI.NumberTheory.Beal.Mordell.Certificate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

open Cyclic Real

theorem finite : Problem :=
  descent exclusion

variable (rat : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)

/-! ## Height -/

private theorem to_bits {x k : ℕ} (h : log x ≤ k * log 2) : x ≤ 2 ^ k := by
  by_contra! hn
  rw [← log_pow] at h
  exact h.not_gt (Real.log_lt_log (by positivity) (by exact_mod_cast hn))

private theorem from_ratio {x y : ℕ} (hx : 0 < x) (n : ℕ) (h : x ≤ 2 ^ n * y) :
    log x ≤ n * log 2 + log y := by
  have hy : 0 < y := Nat.pos_of_mul_pos_left (hx.trans_le h)
  rw [← log_pow, ← log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

include rat d6 d12 in
private theorem bounds {C A J : ℕ} (h : PrimitiveSum C A J)
    (fc : Full 3 C) (fa : Full 4 A) (fj : Full 7 J) :
    max A (max J C) ≤ 2 ^ 191 ∧ (Full 11 J → J ≤ 2 ^ 167) := by
  by_cases big : max C A ≤ 2 * J
  · have := rat.c3_lt h.cab fj fc (fa.mono (by decide)) big
    exact ⟨by omega, fun _ => by omega⟩

  let M := max A (max J C)
  have hp : 0 < M := h.b_pos.trans_le (le_max_left ..)
  have ma : M ≤ 2 * A := by have := h.a_le; unfold M; omega
  have large : log M ≤ 1 * log 2 + log A := by simpa using from_ratio hp 1 (by simpa using ma)

  rcases le_total (log M / 3) 10 with low|high
  · have hlow : M ≤ 2 ^ 167 :=
      to_bits (by push_cast; linarith only [low, log_two_gt_d9])
    unfold M at hlow
    exact ⟨by omega, fun _ => by omega⟩

  have joint {n : ℕ} {r : ℝ} (full : Full n J) (rate : LongWeight n r) :
      0.22362 * log A + r * log J ≤ log M / 3 + 2.333 := by
    rw [← max_eq_left high]
    exact d6.bound h.bca .four rate fa full fc

  have coarse : M ≤ 2 ^ 191 := by
    by_cases tiny : 256 * J ≤ A
    · have := d12.sharp h.acb fc (fj.mono (by decide)) fa tiny
      unfold M; omega
    have mid := from_ratio hp (y := J) 9 (by omega)
    apply to_bits
    push_cast at mid ⊢
    linarith only [joint fj .seven, large, mid, log_two_gt_d9]

  refine ⟨coarse, fun fj' => to_bits ?_⟩
  have upper : log M ≤ (191:ℕ) * log 2 := by
    rw [← log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast coarse)
  push_cast at upper ⊢
  linarith only [joint fj' .eleven, large, upper, log_two_gt_d9]

/-! ## Assembly -/

private theorem signs {a b c k : ℕ} (h : PrimitiveSum (a ^ 3) (b ^ 4) (c ^ k)) (hk : Odd k) :
    ∃ v z : ℤ, v.natAbs = a ∧ z.natAbs = c ∧
      (b : ℤ) ^ 4 + v ^ 3 = z ^ k := by
  have three : Odd 3 := by decide
  rcases h.eqn with e|e|e
  · refine ⟨-a, -c, by simp, by simp, ?_⟩
    rw [three.neg_pow, hk.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · refine ⟨-a, c, by simp, rfl, ?_⟩
    rw [three.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · exact ⟨a, c, rfl, rfl, by simp only [← Int.natCast_pow]; omega⟩

private theorem root_pos {a k : ℕ} (h : 0 < a ^ k) (hk : k ≠ 0) : 0 < a :=
  Nat.pos_of_ne_zero (fun e => h.ne' (e.symm ▸ zero_pow hk))

include rat d6 d12 in
theorem exclude34 (klein : Klein.HeightExclusion) :
    ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k := by
  intro k prime hk a b c h
  have odd := prime.odd_of_ne_two (by omega)
  have ha := root_pos h.a_pos (by decide)
  have hb := root_pos h.b_pos (by decide)
  have hc := root_pos h.c_pos prime.ne_zero
  have full := Full.pow hc k
  obtain ⟨coarse, fine⟩ := bounds rat d6 d12 h (Full.pow ha _) (Full.pow hb _) (full.mono hk)
  obtain ⟨v, z, hv, hz, eq⟩ := signs h odd
  have da : a ∣ a ^ 3 := dvd_pow_self _ (by decide)

  by_cases small : k = 7 ∨ c = 1
  · have reduce : z ^ 7 = z ^ k := by
      rcases small with rfl|unit
      · rfl
      have : z = 1 ∨ z = -1 := by omega
      rcases this with rfl|rfl
      · simp
      · rw [odd.neg_one_pow]
        decide
    apply klein b v z (eq.trans reduce.symm) (by omega) (by omega) (by omega)
    · rw [Int.gcd, hv]
      exact h.ab.symm.of_dvd (dvd_pow_self _ (by decide)) da
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      omega
    · rw [Int.natAbs_pow, hv]
      omega
    · rw [reduce, Int.natAbs_pow, hz]
      omega

  have large : 11 ≤ k := by
    have : k ≠ 9 := by rintro rfl; revert prime; decide
    rcases odd with ⟨m, rfl⟩
    omega
  have zabs : |z| = (c:ℤ) := by simp [← hz]
  have cube : a < 2 ^ 64 := by
    by_contra! big
    have := Nat.pow_le_pow_left big 3
    omega
  have cop : IsCoprime (-v) z := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_neg, hv, hz]
    exact h.ac.of_dvd da (dvd_pow_self _ prime.ne_zero)
  obtain ⟨m, rfl⟩ := odd
  apply finite (y := (b : ℤ) ^ 2) (m := m)
    (by rw [zabs]; omega) (by omega) _ (by omega) cop
  · grobner
  · rw [zabs]
    exact_mod_cast fine (full.mono large)

end OAI.NumberTheory.Beal.Mordell
