module

public import Mathlib.Analysis.SpecificLimits.Normed
public import OAI.Analysis.Nonarchimedean.Basic
public import OAI.Analysis.Nonarchimedean.Ultrametric.Basic

/-!
# Perturbing units

Let `A` be a complete ultrametric normed ring, not necessarily commutative.
Any approximate right inverse of a unit to error < 1 gives the norm of its inverse
exactly. We record this and the standard geometric-series perturbation lemma
with the exact norm. Use `Ring.inverse`, denoted `x⁻¹ʳ` with `open scoped Ring`.
-/

public section

open scoped Ring

namespace OAI.Analysis.Nonarchimedean.Ultrametric

variable {A : Type*} {x y : A} {r s t u : ℝ}

section
variable [SeminormedRing A]

theorem norm_inverse_sub_inverse_le (hx : IsUnit x) (hy : IsUnit y) :
    ‖x⁻¹ʳ - y⁻¹ʳ‖ ≤ ‖x⁻¹ʳ‖ * ‖x - y‖ * ‖y⁻¹ʳ‖ := by
  have hh : x⁻¹ʳ * (y - x) * y⁻¹ʳ = x⁻¹ʳ - y⁻¹ʳ := by
    rw [_root_.mul_sub, sub_mul, Ring.mul_inverse_cancel_right _ _ hy,
      Ring.inverse_mul_cancel _ hx, one_mul]
  rw [← hh, norm_sub_rev x y]
  exact mul (norm_mul_le _ _) le_rfl

theorem norm_inverse_sub_le (hx : IsUnit x) (y : A) :
    ‖x⁻¹ʳ - y‖ ≤ ‖x * y - 1‖ * ‖x⁻¹ʳ‖ := by
  rw [norm_sub_rev, mul_comm]
  have h := norm_mul_le x⁻¹ʳ (x * y - 1)
  rwa [_root_.mul_sub, Ring.inverse_mul_cancel_left _ _ hx, mul_one] at h

theorem norm_inverse_eq [IsUltrametricDist A] (hx : IsUnit x) (h : ‖x * y - 1‖ < 1) :
    ‖x⁻¹ʳ‖ = ‖y‖ :=
  (norm_eq_of_le ((norm_sub_rev _ _).le.trans (norm_inverse_sub_le hx y)) h).symm

end

variable [NormedRing A] [HasSummableGeomSeries A]

theorem isUnit_near_one (h : ‖x - 1‖ < 1) : IsUnit x := by
  have := isUnit_one_sub_of_norm_lt_one ((norm_sub_rev _ _).trans_lt h)
  rwa [sub_sub_cancel] at this

variable [IsUltrametricDist A]

/-- Approximate right inverse, when the monoid is Dedekind-finite (in
particular for commutative rings or square matrices over such rings). -/
theorem isUnit_of_approx_right_inverse [IsDedekindFiniteMonoid A] (h : ‖x * y - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y‖ :=
  have hx := isUnit_of_mul_isUnit_left (isUnit_near_one h)
  ⟨hx, norm_inverse_eq hx h⟩

/-- A left and a right inverse up to error less than one suffice in an
ultrametric ring with summable geometric series. -/
theorem isUnit_of_approx_inverses {z : A} (h : ‖x * y - 1‖ < 1) (h' : ‖z * x - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y‖ := by
  have hx : IsUnit x := by
    obtain ⟨w, hw⟩ := (isUnit_near_one h).exists_right_inv
    obtain ⟨v, hv⟩ := (isUnit_near_one h').exists_left_inv
    exact isUnit_iff_exists_and_exists.mpr
      ⟨⟨y * w, by rwa [← mul_assoc]⟩, ⟨v * z, by rwa [mul_assoc]⟩⟩
  exact ⟨hx, norm_inverse_eq hx h⟩

theorem norm_inverse_le_one_of_near_one [NormOneLeOne A] (h : ‖x - 1‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ ≤ 1 :=
  have hx := isUnit_near_one h
  ⟨hx, (norm_inverse_eq (y := 1) hx (by rwa [mul_one])).le.trans norm_one_le⟩

/-- Standard perturbation lemma, with exact inverse norm. -/
theorem norm_inverse_eq_of_near (hy : IsUnit y) (h : ‖x - y‖ * ‖y⁻¹ʳ‖ < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ = ‖y⁻¹ʳ‖ := by
  have h' : ‖x * y⁻¹ʳ - 1‖ < 1 := by
    rw [← Ring.mul_inverse_cancel _ hy, ← sub_mul]
    exact (norm_mul_le _ _).trans_lt h
  have hx := hy.ringInverse.mul_right_iff.mp (isUnit_near_one h')
  exact ⟨hx, norm_inverse_eq hx h'⟩

theorem norm_inverse_le_of_near (hy : IsUnit y) (hy' : ‖y⁻¹ʳ‖ ≤ r) (h : ‖x - y‖ * r < 1) :
    IsUnit x ∧ ‖x⁻¹ʳ‖ ≤ r := by
  obtain ⟨hx, hx'⟩ := norm_inverse_eq_of_near hy
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)) h)
  exact ⟨hx, hx'.le.trans hy'⟩

theorem relativelyClose_inverse (hy : IsUnit y) (hy' : ‖y⁻¹ʳ‖ ≤ r) (hu : u < 1)
    (h : ‖x - y‖ * r ≤ u) :
    IsUnit x ∧ RelativelyClose u x⁻¹ʳ y⁻¹ʳ r := by
  obtain ⟨hx, hx'⟩ := norm_inverse_le_of_near hy hy' (h.trans_lt hu)
  refine ⟨hx, hx', hy', (norm_inverse_sub_inverse_le hx hy).trans ?_⟩
  have hr := (norm_nonneg _).trans hy'
  have h₁ : ‖x⁻¹ʳ‖ * ‖x - y‖ ≤ u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx' (norm_nonneg _)).trans h
  exact mul_le_mul h₁ hy' (norm_nonneg _) ((mul_nonneg (norm_nonneg _) hr).trans h)

end OAI.Analysis.Nonarchimedean.Ultrametric
