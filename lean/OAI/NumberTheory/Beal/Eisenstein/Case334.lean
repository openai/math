/-
For prior work on the (3,3,4) signature, see Bruin, “On Powers as Sums of Two Cubes”.
The descent here uses Mathlib's not_fermat_42.
-/
module

public import OAI.NumberTheory.Beal.Eisenstein.TwoCube
import OAI.NumberTheory.Beal.Eisenstein.Descent334
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Tactic.Linarith

namespace OAI.NumberTheory.Beal.Eisenstein

open QuadraticAlgebra Descent334

private theorem fermat_two {r s v : ℤ} (hs : s ≠ 0)
    (he : r^4 = s^4 + 2*v^2) : v = 0 := by
  by_contra hv
  have hr : r ≠ 0 := by
    intro h; rw [h] at he
    nlinarith [sq_nonneg (s^2), sq_pos_of_ne_zero hv]
  exact not_fermat_42 (mul_ne_zero hr hs) hv (c := s^4+v^2) (by rw [mul_pow,he]; ring)

/-- Tracing an Eisenstein fourth power. -/
private def tr (z : Eisenstein) : ℤ := 2*z.re - z.im

private theorem tr_pow (z : Eisenstein) :
    tr (z^4) = 2*((tr z)^2 - z.norm)^2 - (tr z)^4 := by
  simp [tr, pow_succ, norm_def]; ring

private theorem first {x y s : ℤ} {β : Eisenstein} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : ¬3 ∣ x+y)
    (hs : x+y = s^4) (ht : x^2-x*y+y^2 = β.norm^4)
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = β^4 ∨
          ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(β^4)) :
    False := by
  have htr : tr (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)) = -(s^4) := by
    rw [← hs]; simp [tr,sq]; ring
  rw [hs] at hd
  rcases he with he|he
  · rw [he,tr_pow] at htr
    have hs0 : s ≠ 0 := by rintro rfl; simp at hd
    have hf : (tr β)^4 = s^4 + 2*((tr β)^2 - β.norm)^2 := by omega
    have hv := fermat_two hs0 hf
    have hb : β.norm^2 = x+y := by
      rw [hv] at hf
      rw [← sub_eq_zero.mp hv, ← pow_mul, hs]
      simpa using hf
    rw [show β.norm^4 = (x+y)^2 by rw [← hb]; ring] at ht
    exact mul_ne_zero hx hy (by linarith)
  · have hneg (z : Eisenstein) : tr (-z) = -tr z := by simp [tr]; ring
    rw [he,hneg,tr_pow] at htr
    have hv : 3 ∣ (tr β)^2 - β.norm :=
      ⟨β.re^2 - β.re*β.im, by simp only [tr,norm_def]; ring⟩
    have hv2 : 3 ∣ ((tr β)^2 - β.norm)^2 := dvd_pow hv (by decide)
    have hrs (r : ℤ) : r^4%3 = 0 ∨ r^4%3 = 1 := by
      rw [show r^4 = (r^2)^2 by ring]; exact sq_three _
    have hr := hrs (tr β)
    have hs' := hrs s
    omega

/-- Exclusion of two signed cubes equalling a fourth power. -/
public theorem no_334 {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (hz : 0 < z) :
    x^3+y^3 ≠ z^4 := by
  intro he
  obtain ⟨e,s,β,h,he'⟩ := split_pm (by decide) hc hz he
  have he1 := h.e_le
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · refine first hx hy (by rw [← h.e_sum]; decide)
      (s := s) (by simpa using h.sum_eq) (β := β) (by simpa using h.norm_eq) ?_
    simpa [show Even (4:ℕ) from ⟨2,rfl⟩] using he'
  · have hs : x+y = 27*s^4 := h.sum_eq
    have ht : x^2-x*y+y^2 = 3*β.norm^4 := by simpa using h.norm_eq
    have hr : (x+y)^2 = 243*s^8*3 := by rw [hs]; ring
    refine no_second h.s_pos.ne' (t := β.norm) ?_ (d := x-y) ?_
    · exact h.coprime_sum.pow_right.of_isCoprime_of_dvd_right ⟨_,hr⟩
    · linarith

end OAI.NumberTheory.Beal.Eisenstein
