module

public import Mathlib.RingTheory.Int.Basic
import OAI.NumberTheory.Beal.QuarticCube.Gaussian
import OAI.NumberTheory.Beal.QuarticCube.Descent

/-!
# Sum of two fourth powers as a cube

Classical method (Lucas; cf. Yigan's question quoting a Baker exercise on
the reduction to u⁴ − 3v⁴ = w²; see also John Omielan's comment there and
related attempt by mekkuin95). https://math.stackexchange.com/q/5017037

Write x² + i y² = (a − i b)³. Assume 3 ∤ a. Then a(a²−3b²)=x² is
a coprime product, with second factor not a negative square mod 3, so
both factors are positive squares. Hence 3 divides b (otherwise we'd also
have b²−3a² positive). Write b=−3c. Then c(a²−3c²)=(y/3)² and again both
factors are positive squares. Apply descent.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.QuarticCube

private lemma extract {a b x : ℤ} (hx : x ≠ 0)
    (hc : IsCoprime a b) (hb : b % 3 = 1) (he : a * b = x ^ 2) :
    0 < b ∧ ∃ u w : ℤ, 0 < u ∧ a = u ^ 2 ∧ b = w ^ 2 := by
  obtain ⟨w, hw⟩ := Int.sq_of_isCoprime hc.symm ((mul_comm ..).trans he)
  have hw' : b = w ^ 2 := by have := sq3 w; omega
  have hp : 0 < a ∧ 0 < b := by
    have := (mul_pos_iff.mp (he.symm ▸ sq_pos_of_ne_zero hx) :
      0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0)
    have := sq_nonneg w
    omega
  obtain ⟨u, hu, hu'⟩ := extract_pow (by decide) hp.1 hc he
  exact ⟨hp.2, u, w, hu, hu', hw'⟩

private lemma mod3 {a : ℤ} (ha : IsCoprime a 3) (b : ℤ) :
    (a ^ 2 - 3 * b ^ 2) % 3 = 1 := by
  rw [cop3] at ha
  have := sq3 a
  omega

private lemma first {a b x : ℤ} (hx : x ≠ 0)
    (hc : IsCoprime a b) (ha : IsCoprime a 3) (he : a * (a ^ 2 - 3 * b ^ 2) = x ^ 2) :
    0 < a ^ 2 - 3 * b ^ 2 ∧ ∃ u : ℤ, 0 < u ∧ a = u ^ 2 := by
  have hc' : IsCoprime a (a ^ 2 - 3 * b ^ 2) := by
    rw [sq a, IsCoprime.mul_sub_left_right_iff]
    exact ha.mul_right hc.pow_right
  obtain ⟨hp, u, _, hu, hu', -⟩ := extract hx hc' (mod3 ha b) he
  exact ⟨hp, u, hu, hu'⟩

private lemma finish {a b x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime a b) (ha : IsCoprime a 3)
    (he : a * (a ^ 2 - 3 * b ^ 2) = x ^ 2)
    (hf : b * (b ^ 2 - 3 * a ^ 2) = y ^ 2) : False := by
  obtain ⟨hp, u, hu, hu'⟩ := first hx hc ha he
  have hb : 3 ∣ b := by
    by_contra h
    have := (first hy hc.symm (cop3.mpr h) hf).1
    have := sq_nonneg a
    omega
  obtain ⟨c, rfl⟩ : -3 ∣ b := neg_dvd.mpr hb
  obtain ⟨t, rfl⟩ : 3 ∣ y :=
    Int.prime_three.dvd_of_dvd_pow (hf ▸ dvd_mul_of_dvd_left hb _ : 3 ∣ y ^ 2)
  have ht : t ≠ 0 := by omega
  have ht' : c * (a ^ 2 - 3 * c ^ 2) = t ^ 2 := by
    apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
    calc
      _ = -3 * c * ((-3 * c) ^ 2 - 3 * a ^ 2) := by ring
      _ = (3 * t) ^ 2 := hf
      _ = _ := by ring
  replace hc := hc.of_mul_right_right
  have hc' : IsCoprime c (a ^ 2 - 3 * c ^ 2) := by
    rw [sq c, ← mul_assoc, IsCoprime.sub_mul_right_right_iff]
    exact hc.symm.pow_right
  obtain ⟨-, v, w, hv, rfl, hw⟩ := extract ht hc' (mod3 ha c) ht'
  rw [hu'] at ha hc hw
  rw [IsCoprime.pow_left_iff (by decide)] at ha
  rw [IsCoprime.pow_iff (by decide) (by decide)] at hc
  rw [← pow_mul, ← pow_mul] at hw
  exact descent hu hv ha hc hw

public theorem plus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : IsCoprime x y)
    (he : x ^ 4 + y ^ 4 = z ^ 3) : False := by
  have hpar : Odd (x ^ 2 + y ^ 2) := by
    rw [Int.odd_add, Int.odd_pow, Int.even_pow, Int.odd_iff, Int.even_iff]
    have ho := odd_or_odd hc
    rw [Int.odd_iff, Int.odd_iff] at ho
    have := fourth8 x
    have := fourth8 y
    have := cube4 z
    omega
  have h : (x ^ 2) ^ 2 + (y ^ 2) ^ 2 = z ^ 3 := by rw [← pow_mul, ← pow_mul]; exact he
  obtain ⟨a, b, hab, -, hc'⟩ := gaussian (by decide) hc.pow hpar h
  have h₁ : a * (a ^ 2 - 3 * (-b) ^ 2) = x ^ 2 := by
    refine Eq.trans ?_ (congrArg Zsqrtd.re hab)
    simp [pow_succ]
    ring
  have h₂ : -b * ((-b) ^ 2 - 3 * a ^ 2) = y ^ 2 := by
    refine Eq.trans ?_ (congrArg Zsqrtd.im hab)
    simp [pow_succ]
    ring
  replace hc' := hc'.neg_right
  by_cases ha : 3 ∣ a
  · exact finish hy hx hc'.symm (hc'.symm.of_isCoprime_of_dvd_right ha) h₂ h₁
  · exact finish hx hy hc' (cop3.mpr ha) h₁ h₂

end OAI.NumberTheory.Beal.QuarticCube
