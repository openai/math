/-
For related work on differences of fourth powers, see Darmon [DarmonDifference]
and Rozanski [Rozanski].
-/
module

public import Mathlib.RingTheory.Int.Basic
import OAI.NumberTheory.Beal.QuarticCube.Progression
import Mathlib.NumberTheory.FLT.Three

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube

private lemma extract {u v w k z : ℤ} (hc : IsCoprime u v)
    (he : u ^ 2 + v ^ 2 = k * w) (h : u * v * w = z ^ 3) :
    ∃ a b c : ℤ, u = a ^ 3 ∧ v = b ^ 3 ∧ w = c ^ 3 ∧ IsCoprime a b ∧
      (a ^ 2) ^ 3 + (b ^ 2) ^ 3 = k * c ^ 3 := by
  have hc' : IsCoprime (u * v) (k * w) := by
    rw [← he]
    apply IsCoprime.mul_left
    · rw [sq u]; exact hc.pow_right.mul_add_left_right _
    · rw [sq v]; exact hc.symm.pow_right.add_mul_left_right _
  obtain ⟨⟨m, hm⟩, c, rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hc'.of_mul_right_right (by decide) h
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide) hm
  rw [IsCoprime.pow_iff (by decide) (by decide)] at hc
  exact ⟨a, b, c, rfl, rfl, rfl, hc, by rw [← he]; ring⟩

private lemma opposite {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (ho : Odd (x + y)) (he : x ^ 4 - y ^ 4 = z ^ 3) : False := by
  have hc' : IsCoprime (x + y) (x - y) := by
    rw [show x - y = 2 * x - (x + y) * 1 by ring, IsCoprime.sub_mul_left_right_iff]
    apply (Int.isCoprime_two_right.mpr ho).mul_right
    simpa using hc.symm.mul_add_left_left 1
  have hp : (x + y) * (x - y) * (x ^ 2 + y ^ 2) = z ^ 3 := by rw [← he]; ring
  obtain ⟨a, b, c, ha, hb, -, hab, he'⟩ := extract (k := 2) hc' (by ring) hp
  refine AP.descent ?_ hab.pow ?_ ?_ he'
  · intro h
    have : 4 * (x * y) = 0 := by
      calc
        _ = (x + y)^2 - (x - y)^2 := by ring
        _ = (a ^ 2)^3 - (b ^ 2)^3 := by rw [ha, hb]; ring
        _ = 0 := by rw [h, sub_self]
    exact mul_ne_zero (by decide) (mul_ne_zero hx hy) this
  · rw [Int.odd_iff] at ho
    have := cube4 a
    have := cube4 b
    have := sq8 a
    have := sq8 b
    omega
  · intro h
    have := sq3 a
    have := sq3 b
    have hb3 : 3 ∣ b := by omega
    have := cop3.mp (hab.of_isCoprime_of_dvd_right hb3)
    omega

public theorem minus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : IsCoprime x y) (he : x ^ 4 - y ^ 4 = z ^ 3) : False := by
  by_cases ho : Odd (x + y)
  · exact opposite hx hy hc ho he
  rw [Int.odd_iff] at ho
  obtain ⟨u, hu⟩ : 2 ∣ x + y := by omega
  obtain ⟨v, hv⟩ : 2 ∣ x - y := by omega
  obtain rfl : x = u + v := by omega
  obtain rfl : y = u - v := by omega
  have hc' : IsCoprime u v := by
    obtain ⟨p, q, hp⟩ := hc
    exact ⟨p + q, p - q, by rw [← hp]; ring⟩
  have hp : 8 * (u * v * (u ^ 2 + v ^ 2)) = z ^ 3 := by rw [← he]; ring
  obtain ⟨t, rfl⟩ : 2 ∣ z :=
    Int.prime_two.dvd_of_dvd_pow (show 2 ∣ z ^ 3 by omega)
  have hp' : u * v * (u ^ 2 + v ^ 2) = t ^ 3 := by
    apply mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0)
    rw [hp]
    ring
  obtain ⟨a, b, c, ha, hb, hw, -, he'⟩ := extract (k := 1) hc' (by ring) hp'
  rw [one_mul] at he'
  rw [hw, ha, hb] at hp'
  have hn : a ^ 3 * b ^ 3 * c ^ 3 ≠ 0 := hp' ▸ pow_ne_zero 3 (by omega : t ≠ 0)
  simp only [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff (by decide : 3 ≠ 0)] at hn
  exact fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree _ _ _
    (pow_ne_zero _ hn.1.1) (pow_ne_zero _ hn.1.2) hn.2 he'

end OAI.NumberTheory.Beal.QuarticCube
