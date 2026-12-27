module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur.ChoirBlur
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
Sinc, sinhc, and a general removable quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

open Sonar.Blur

variable {α : Type} [Code α]
  {b : α → ℕ} {z u : α → ℂ}

/-- sinhc, with real part of input clipped to [-n,n]. -/
def sinhcClip (n : ℕ) (z : ℂ) := sinhc ⟨max (-n) (min n z.re), z.im⟩

lemma sinhcClip_eq {n : ℕ} {z : ℂ} (h : |z.re| ≤ n) : sinhcClip n z = sinhc z := by
  rw [sinhcClip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

namespace AF

/-- To divide by z: the numerator is computable and there is
a computable fallback for tiny z. -/
lemma removable {r : α × ℕ → ℂ} {b : α × ℕ → ℕ}
    (hz : AC z) (h : AC (fun x => u x * z x)) (hr : AC r) (hb : F b)
    (tiny : ∀ x n, ‖z x‖ ≤ ulp (b (x,n)) → ‖r (x,n) - u x‖ ≤ ulp n) :
    AC u := by
  obtain ⟨s, hs, e⟩ := hz.normC.approx
  apply limit (g := fun x =>
    if s (x.1, b x+2) < ulp (b x+1) then r x
    else u x.1 * z x.1 * invClip (b x+2) (z x.1))
  · apply ite _ hr ((h.comp F.first).mul _)
    · with_reducible_and_instances fun_prop
    · with_reducible_and_instances fun_prop
  · dsimp only
    intro x n
    obtain ⟨hl, hr⟩ := abs_le.mp (e x (b (x,n)+2))
    have j := ulp_split (b (x,n)+1)
    split
    · exact tiny x n (by linarith [ulp_split (b (x,n)), ulp_pos (b (x,n)+1)])
    · have a : ulp (b (x,n)+2) ≤ ‖z x‖ := by linarith
      rw [invClip_eq a, mul_inv_cancel_right₀ (norm_pos_iff.mp ((ulp_pos _).trans_le a)),
        sub_self, norm_zero]
      exact (ulp_pos n).le

lemma sinh (hz : AC z) (hb : F b) (h : ∀ x, |(z x).re| ≤ b x) :
    AC (fun x => Complex.sinh (z x)) :=
  ((hz.expC hb (fun x => (le_abs_self _).trans (h x))).sub
    (hz.neg.expC hb (fun x => (neg_le_abs _).trans (h x)))).div
    (invConst 2 (.ofNat 2))

private lemma tail {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖1 - sinhc z‖ ≤ ‖z‖ := by
  rcases eq_or_ne z 0 with rfl|hne
  · simp [sinhc]
  rw [sinhc, _root_.ite_eq_right hne, one_sub_div hne, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne), ← sq,
    show z - Complex.sinh z =
      ((Complex.exp (-z) - 1 - -z) - (Complex.exp z - 1 - z))/2 by rw [Complex.sinh]; ring,
    norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num), mul_two]
  apply (norm_sub_le ..).trans (add_le_add _ (Complex.norm_exp_sub_one_sub_id_le hz))
  exact (Complex.norm_exp_sub_one_sub_id_le (by simpa using hz)).trans_eq (by rw [norm_neg])

lemma sinhcC (hz : AC z) (hb : F b) (h : ∀ x, |(z x).re| ≤ b x) :
    AC (fun x => sinhc (z x)) := by
  apply hz.removable _ one F.second
  · intro x n he
    exact (tail (he.trans (ulp_le_one n))).trans he
  · apply (hz.sinh hb h).congr
    intro x
    rcases eq_or_ne (z x) 0 with e|e
    · simp [e]
    · exact (by rw [sinhc, _root_.ite_eq_right e, div_mul_cancel₀ _ e])

@[fun_prop] lemma clipSinhc (hz : AC z) (hb : F b) :
    AC (fun x => sinhcClip (b x) (z x)) := by
  unfold sinhcClip
  apply sinhcC _ hb
  · intro x
    exact abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  · with_reducible_and_instances fun_prop

@[fun_prop] lemma sinc {f : α → ℝ} (hf : AR f) : AR (fun x => Real.sinc (f x)) := by
  have e (t : ℝ) : sinhc (t * Complex.I) = Real.sinc t := by
    rcases eq_or_ne t 0 with rfl|h
    · simp [sinhc]
    · rw [sinhc, _root_.ite_eq_right (mul_ne_zero (Complex.ofReal_ne_zero.mpr h) Complex.I_ne_zero),
        Complex.sinh_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero, Real.sinc_of_ne_zero h,
        Complex.ofReal_div, Complex.ofReal_sin]
  exact ((hf.ofReal.mul const_I).sinhcC (.const 0) (by simp)).re.congr (fun _ => by rw [e]; rfl)

end AF

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
