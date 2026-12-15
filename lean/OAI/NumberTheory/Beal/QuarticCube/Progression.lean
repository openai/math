module

public import OAI.NumberTheory.Beal.QuarticCube.Common
import OAI.NumberTheory.Beal.Eisenstein.TwoCube
import Mathlib.Tactic.LinearCombination

/-!
# A cube progression descent

We use a special case of the classical impossibility of three distinct
cubes in arithmetic progression: take x,y coprime distinct,
x+y ≡ 2 mod 4 and nonzero mod 3. Then if x³+y³ = 2z³, the half sum
t is a cube, and ωx+ω²y = (u+v√−3)³. Hence −t = u(u+3v)(u−3v),
the three factors forming a smaller progression of cubes.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube.AP

open QuadraticAlgebra Eisenstein

private theorem rotate (a : Eisenstein) :
    ∃ b : Eisenstein, Even b.im ∧ b ^ 3 = a ^ 3 := by
  simp only [Int.even_iff]
  by_cases hi : a.im % 2 = 0
  · exact ⟨a, hi, rfl⟩
  by_cases hr : a.re % 2 = 0
  · refine ⟨ω * (ω * a), ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, mul_pow, omega_cube, one_mul, one_mul]
  · refine ⟨ω * a, ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, omega_cube, one_mul]

private lemma even_im_mul {a b : Eisenstein} (ha : Even a.im) (hb : Even b.im) :
    Even (a * b).im := by
  rw [im_mul]
  exact ((hb.mul_left _).add (ha.mul_right _)).add (hb.mul_left _)

private lemma absorb {α : Eisenstein} (hr : Odd α.re) (hi : Even α.im)
    {a : Eisenstein} (ha : Associated (a ^ 3) α) :
    ∃ b : Eisenstein, Even b.im ∧ α = b ^ 3 := by
  obtain ⟨b, hb, hb'⟩ := rotate a
  obtain ⟨u, hu⟩ := ha.symm
  rw [← hb'] at hu
  have h : (α * (u : Eisenstein)).im % 2 = 0 := by
    rw [hu, pow_succ, sq]
    exact Int.even_iff.mp (even_im_mul (even_im_mul hb hb) hb)
  rw [Int.odd_iff] at hr
  rw [Int.even_iff] at hi
  rcases unit_cases u.isUnit with he | he | he | he | he | he <;> rw [he] at h hu
  · rw [mul_one] at hu
    exact ⟨b, hb, hu⟩
  · refine ⟨-b, ?_, ?_⟩
    · rw [im_neg]; exact hb.neg
    · rw [(by decide : Odd 3).neg_pow, ← hu, mul_neg_one, neg_neg]
  all_goals simp [sq] at h
  all_goals omega

private def Bad (t : ℤ) : Prop :=
  Odd t ∧ IsCoprime t 3 ∧ ∃ x y z : ℤ, x ≠ y ∧ IsCoprime x y ∧
    x + y = -2 * t ∧ x ^ 3 + y ^ 3 = 2 * z ^ 3

private lemma param {t : ℤ} (h : Bad t) :
    ∃ u v s : ℤ, v ≠ 0 ∧ IsCoprime u v ∧ t = s ^ 3 ∧
      t = u * ((u + 3 * v) * (u - 3 * v)) := by
  rcases h with ⟨-, ht, x, y, z, hne, hc, ht', he⟩
  obtain ⟨e, α, he1, he2, hα, hcα, -⟩ := pair hc
  have he0 : e = 0 := by rw [cop3] at ht; omega
  have hoc := pair_coprime hα hcα
  rw [he0, pow_zero, one_mul] at hα
  have hr : α.re = -y := by simp [← hα, sq]
  have hi : α.im = x - y := by simp [← hα, sq, sub_eq_add_neg]
  have hp : α.norm * t = (-z) ^ 3 := by
    have : α.norm * (x + y) = x ^ 3 + y ^ 3 := by rw [norm_def, hr, hi]; ring
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination -this - he + α.norm * ht'
  rw [ht'] at hcα
  obtain ⟨⟨n, hn⟩, s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hcα.of_mul_right_right (by decide) hp
  have hn' : α * star α = (n : Eisenstein) ^ 3 := by
    rw [← cast_norm, hn, Int.cast_pow]
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow' hoc hn'
  have ho := odd_or_odd hc
  rw [Int.odd_iff, Int.odd_iff] at ho
  obtain ⟨b, hb, hb'⟩ := absorb (by rw [Int.odd_iff]; omega) (by rw [Int.even_iff]; omega) ha
  rw [hb', star_pow, IsCoprime.pow_iff (by decide) (by decide)] at hoc
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  refine ⟨b.re - v, v, s, ?_, ?_, hs, ?_⟩
  · intro hv0
    rw [hv0, mul_zero] at hv
    rw [hb'] at hi
    simp [pow_succ, hv] at hi
    omega
  · have := coprime_coord hoc
    rw [hv] at this
    simpa [sub_eq_add_neg] using this.of_mul_right_right.add_mul_left_left (-1)
  · have htr : 2 * α.re - α.im = 2 * t := by omega
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [← htr, hb']
    simp [pow_succ, hv]
    ring

private lemma step {t : ℤ} (h : Bad t) : ∃ t' : ℤ, t'.natAbs < t.natAbs ∧ Bad t' := by
  obtain ⟨u, v, s, hv, hc, hs, ht⟩ := param h
  have hu3 : IsCoprime u 3 := by
    have := h.2.1
    rw [ht] at this
    exact this.of_mul_left_left
  have ho := h.1
  rw [ht, Int.odd_mul, Int.odd_mul] at ho
  have hplus : IsCoprime u (u + 3 * v) := by
    simpa using (hu3.mul_right hc).mul_add_left_right 1
  have hminus : IsCoprime u (u - 3 * v) := by
    simpa [sub_eq_add_neg] using (hu3.mul_right hc).neg_right.mul_add_left_right 1
  have hboth : IsCoprime (u + 3 * v) (u - 3 * v) := by
    rw [show u - 3 * v = 2 * u - (u + 3 * v) * 1 by ring,
      IsCoprime.sub_mul_left_right_iff]
    exact (Int.isCoprime_two_right.mpr ho.2.1).mul_right hplus.symm
  obtain ⟨⟨z, hz⟩, n, hn⟩ := Int.eq_pow_of_mul_eq_pow_odd
    (hplus.mul_right hminus) (by decide) (ht.symm.trans hs)
  obtain ⟨⟨x, hx⟩, y, hy⟩ := Int.eq_pow_of_mul_eq_pow_odd hboth (by decide) hn
  have hne : x ≠ y := by rintro rfl; omega
  have hpar : (x + y) % 4 = 2 := by
    rw [Int.odd_iff, Int.odd_iff, Int.odd_iff] at ho
    have := cube4 x
    have := cube4 y
    omega
  obtain ⟨t', ht'⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  rw [hx, hy, IsCoprime.pow_iff (by decide) (by decide)] at hboth
  refine ⟨t', ?_, by rw [Int.odd_iff]; omega, ?_, x, y, z, hne, hboth, ht', by omega⟩
  · have hb {a : ℤ} (ha : a ^ 3 ∣ t) : a.natAbs ≤ t.natAbs := by
      have hodd := Int.odd_iff.mp h.1
      exact Nat.le_of_dvd (by omega)
        (Int.natAbs_dvd_natAbs.mpr ((dvd_pow_self a (by decide : 3 ≠ 0)).trans ha))
    have bx := hb (a := x) (by rw [ht, hx]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    have by' := hb (a := y) (by rw [ht, hy]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _)
    omega
  · rw [cop3] at hu3 ⊢
    have := cube3 x
    have := cube3 y
    omega

public theorem descent {x y z : ℤ} (hne : x ≠ y) (hc : IsCoprime x y)
    (hpar : (x + y) % 4 = 2) (h3 : ¬ 3 ∣ x + y) (he : x ^ 3 + y ^ 3 = 2 * z ^ 3) : False := by
  obtain ⟨t, ht⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  have hbad : Bad t :=
    ⟨by rw [Int.odd_iff]; omega, by rw [cop3]; omega, x, y, z, hne, hc, ht, he⟩
  suffices h : ∀ u : ℤ, ¬Bad u from h t hbad
  intro u
  induction u using (measure Int.natAbs).wf.induction with
  | h u ih =>
    intro hu
    obtain ⟨u', hlt, hu'⟩ := step hu
    exact ih u' hlt hu'

end OAI.NumberTheory.Beal.QuarticCube.AP
