module

public import OAI.ArithmeticGeometry.Langlands.Slot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-!
# One-sided angle estimates for slots
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Slot

open Real UpperHalfPlane

variable {z : ℍ} {t : ℝ}

lemma angle_nonneg (z : ℍ) (t : ℝ) : 0 ≤ angle z t := by
  refine div_nonneg (Complex.arg_nonneg_iff.mpr ?_) pi_pos.le
  rw [Complex.add_im, Complex.ofReal_im, zero_add]
  exact z.im_pos.le

lemma angle_le_one (z : ℍ) (t : ℝ) : angle z t ≤ 1 := by
  exact (div_le_one pi_pos).mpr (Complex.arg_le_pi _)

/-- How many units of height suffice for loss < δ. -/
def reach (d : ℕ) (δ : ℝ) : ℝ := (d + 1) / δ

lemma reach_pos (d : ℕ) {δ : ℝ} (h : 0 < δ) : 0 < reach d δ :=
  div_pos (by positivity) h

variable {d : ℕ} {δ : ℝ}

private lemma small_angle {x y θ : ℝ} (hy : 0 < y)
    (hθ : 0 ≤ θ) (htan : tan θ = y / x)
    (hxθ : 0 < x → θ < π / 2) (hδ : 0 < δ) (h : reach d δ * y ≤ x) :
    d * (θ / π) < δ := by
  have hx : 0 < x := (mul_pos (reach_pos _ hδ) hy).trans_le h
  have l : θ ≤ y / x := htan ▸ le_tan hθ (hxθ hx)
  have l' := (div_le_self hθ (show 1 ≤ π by linarith only [two_le_pi])).trans l
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left l' (Nat.cast_nonneg d))
  rw [← mul_div_assoc, div_lt_iff₀ hx]
  rw [reach, div_mul_eq_mul_div, div_le_iff₀ hδ] at h
  linarith only [hy, h]

lemma angle_small (hδ : 0 < δ) (h : reach d δ * z.im ≤ t + z.re) :
    d * angle z t < δ := by
  let u : ℂ := t + (z : ℂ)
  have hx : u.re = t + z.re := rfl
  have hy : u.im = z.im := zero_add _
  rw [← hx, ← hy] at h
  have hp : 0 < u.im := hy.symm ▸ z.im_pos
  apply small_angle hp (Complex.arg_nonneg_iff.mpr hp.le) (Complex.tan_arg u) _ hδ h
  exact fun hx => Complex.arg_lt_pi_div_two_iff.mpr (.inl hx)

lemma complement_small (hδ : 0 < δ) (h : reach d δ * z.im ≤ -(t + z.re)) :
    d * (1 - angle z t) < δ := by
  let u : ℂ := t + (z : ℂ)
  have hx : u.re = t + z.re := rfl
  have hy : u.im = z.im := zero_add _
  rw [← hx, ← hy] at h
  have hp : 0 < u.im := hy.symm ▸ z.im_pos
  have hc : 1 - angle z t = (π - u.arg) / π := by
    rw [sub_div, div_self pi_pos.ne']
    rfl
  rw [hc]
  refine small_angle hp (sub_nonneg.mpr (Complex.arg_le_pi u)) ?_ ?_ hδ h
  · rw [tan_pi_sub, Complex.tan_arg, div_neg]
  · intro hx
    have hl : ¬u.arg ≤ π / 2 := fun h =>
      (Complex.arg_le_pi_div_two_iff.mp h).elim
        (not_le.mpr (neg_pos.mp hx)) (not_lt.mpr hp.le)
    linarith only [hl]

end OAI.ArithmeticGeometry.Langlands.Slot
