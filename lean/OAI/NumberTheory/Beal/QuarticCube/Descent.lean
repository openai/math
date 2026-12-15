module

public import OAI.NumberTheory.Beal.QuarticCube.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Descent for u⁴ − 3v⁴ = w²

Factor u⁴ − w² to get u² = p⁴ + 12q⁴.
Factor u² − p⁴ to get r⁴ − 3s⁴ = p².
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube

public theorem extract_pow {a b z : ℤ} {n : ℕ} (hn : n ≠ 0)
    (ha : 0 < a) (hc : IsCoprime a b) (h : a * b = z ^ n) :
    ∃ p : ℤ, 0 < p ∧ a = p ^ n := by
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hc h
  have he : a = |w| ^ n := by
    rw [pow_abs, ← Int.natCast_natAbs, Int.associated_iff_natAbs.mp hw,
      Int.natAbs_of_nonneg ha.le]
  refine ⟨|w|, lt_of_le_of_ne (abs_nonneg w) ?_, he⟩
  intro hz
  rw [he, ← hz, zero_pow hn] at ha
  exact lt_irrefl _ ha

private lemma extract_scaled {a b k l z : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : IsCoprime a b)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ∣ a) (hl' : l ∣ b)
    (h : a * b = k * l * z ^ 4) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ a = k * p ^ 4 ∧ b = l * q ^ 4 := by
  obtain ⟨a, rfl⟩ := hk'
  obtain ⟨b, rfl⟩ := hl'
  rw [mul_mul_mul_comm, mul_right_inj' (mul_pos hk hl).ne'] at h
  replace hc := hc.of_mul_left_right.of_mul_right_right
  rw [mul_pos_iff_of_pos_left hk] at ha
  rw [mul_pos_iff_of_pos_left hl] at hb
  obtain ⟨p, hp, hp'⟩ := extract_pow (by decide) ha hc h
  rw [mul_comm] at h
  obtain ⟨q, hq, hq'⟩ := extract_pow (by decide) hb hc.symm h
  exact ⟨p, q, hp, hq, by rw [hp'], by rw [hq']⟩

private lemma halves {x y z p : ℤ} (hx : 0 < x) (hz : 0 < z) (hc : IsCoprime x z)
    (he : x ^ 2 - y ^ 2 = 4 * z) (hp : Prime p) (hd : p ∣ z) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧ a * b = z ∧ p ∣ b ∧
      x = a + b ∧ (y = a - b ∨ -y = a - b) := by
  obtain ⟨a, ha⟩ : 2 ∣ x + y := by
    have := sq8 x
    have := sq8 y
    omega
  let b := x - a
  have hb : x - y = 2 * b := by unfold b; omega
  have prod : a * b = z := by
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    rw [← he, sq_sub_sq, ha, hb]
    ring
  have hpos : 0 < a ∧ 0 < b := by
    rw [← prod, mul_pos_iff] at hz
    omega
  have hc' : IsCoprime a b := by
    rw [← prod] at hc
    simpa [b, sub_eq_add_neg] using hc.of_mul_right_left.symm.add_mul_left_right (-1)
  rw [← prod] at hd
  rcases hp.dvd_or_dvd hd with hd | hd
  · exact ⟨b, a, hpos.2, hpos.1, hc'.symm, (mul_comm ..).trans prod, hd, by omega, .inr (by omega)⟩
  · exact ⟨a, b, hpos.1, hpos.2, hc', prod, hd, by omega, .inl (by omega)⟩

private lemma first_orientation {a b z u : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : IsCoprime a b) (h : a * b = 12 * z ^ 4) (hd : 2 ∣ b)
    (hu : u ^ 2 = a + b) : 12 ∣ b := by
  have ha2 := hc.of_isCoprime_of_dvd_right hd
  have ha4 : IsCoprime 4 a := ha2.symm.pow_left (m := 2)
  have hb4 : 4 ∣ b := ha4.dvd_of_dvd_mul_left (by rw [h]; omega)
  have : 3 ∣ a * b := by rw [h]; omega
  rcases Int.prime_three.dvd_or_dvd this with hd3 | hd3
  · obtain ⟨p, q, -, -, he, -⟩ :=
      extract_scaled ha hb hc (by decide) (by decide) hd3 hb4 h
    rw [Int.isCoprime_two_right, Int.odd_iff] at ha2
    have := fourth8 p
    have := sq8 u
    omega
  · omega

private def Bad (u : ℤ) : Prop :=
  0 < u ∧ IsCoprime u 3 ∧ ∃ v w : ℤ, 0 < v ∧ IsCoprime u v ∧ u ^ 4 - 3 * v ^ 4 = w ^ 2

private lemma first_step {u : ℤ} (h : Bad u) :
    ∃ p q : ℤ, 0 < q ∧ IsCoprime u (3 * q ^ 4) ∧ u ^ 2 = p ^ 4 + 12 * q ^ 4 := by
  rcases h with ⟨hu, hu3, v, w, hv, hc, he⟩
  obtain ⟨z, rfl⟩ : 2 ∣ v := by
    have := fourth8 u
    have := fourth8 v
    have := sq8 w
    omega
  have hz : 0 < z := by omega
  have he' : (u ^ 2)^2 - w ^ 2 = 4 * (12 * z ^ 4) := by linear_combination he
  have hu12 : IsCoprime u 12 := hu3.mul_right (hc.of_mul_right_left.pow_right (n := 2))
  obtain ⟨a, b, ha, hb, hc', hprod, hd, hu', -⟩ :=
    halves (by positivity) (by positivity)
      (hu12.mul_right hc.of_mul_right_right.pow_right).pow_left he' Int.prime_two (by omega)
  have hd12 := first_orientation ha hb hc' hprod hd hu'
  obtain ⟨p, q, -, hq, rfl, rfl⟩ :=
    extract_scaled ha hb hc' (by decide) (by decide) (one_dvd a) hd12 hprod
  rw [one_mul] at hu' hc'
  refine ⟨p, q, hq, ?_, hu'⟩
  have : IsCoprime (u ^ 2) (12 * q ^ 4) := by
    rw [hu']
    simpa using hc'.add_mul_left_left 1
  rw [IsCoprime.pow_left_iff (by decide)] at this
  exact hu3.mul_right this.of_mul_right_right

private lemma step {u : ℤ} (h : Bad u) :
    ∃ r : ℤ, r < u ∧ Bad r := by
  obtain ⟨p, q, hq, hc, he⟩ := first_step h
  have he' : u ^ 2 - (p ^ 2) ^ 2 = 4 * (3 * q ^ 4) := by linear_combination he
  obtain ⟨a, b, ha, hb, hc', hprod, hd, hu, hy⟩ :=
    halves h.1 (by positivity) hc he' Int.prime_three (dvd_mul_right ..)
  obtain ⟨r, s, hr, hs, rfl, rfl⟩ :=
    extract_scaled ha hb hc' (by decide) (by decide) (one_dvd a) hd hprod
  rw [one_mul] at hu hy hc'
  rw [IsCoprime.pow_left_iff (by decide), IsCoprime.mul_right_iff,
    IsCoprime.pow_right_iff (by decide)] at hc'
  refine ⟨r, ?_, hr, hc'.1, s, p, hs, hc'.2, ?_⟩
  · have : r ≤ r ^ 4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ r by omega) (show 1 ≤ 4 by decide)
    omega
  · rcases hy with hy | hy
    · exact hy.symm
    have := sq3 p
    have := sq3 (r ^ 2)
    have := sq3 r
    have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    have := cop3.mp hc'.1
    omega

public theorem descent {u v w : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hu3 : IsCoprime u 3) (hc : IsCoprime u v) (he : u ^ 4 - 3 * v ^ 4 = w ^ 2) :
    False := by
  classical
  have hex : ∃ n : ℕ, Bad n :=
    ⟨u.toNat, by rw [Int.toNat_of_nonneg hu.le]; exact ⟨hu, hu3, v, w, hv, hc, he⟩⟩
  obtain ⟨r, hlt, hr⟩ := step (Nat.find_spec hex)
  have hpos := hr.1
  apply Nat.find_min hex (m := r.toNat) (by omega)
  simpa [Int.toNat_of_nonneg hpos.le] using hr

end OAI.NumberTheory.Beal.QuarticCube
