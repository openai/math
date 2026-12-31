module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Book
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas

/-!
# Dilation of book placements

For homogeneity of generic directed prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {N : Type*}

namespace RayStar

/-- Outward dilation by a nonnegative scalar (returns center if negative). -/
def dilate (r : ℝ) : RayStar N → RayStar N
  | .center => 0
  | .tip i t _ => ray i (r*t)

@[simp] theorem dilate_zero (r : ℝ) : dilate r (0 : RayStar N) = 0 := rfl

theorem dilate_ray {r : ℝ} (hr : 0 ≤ r) (i : N) (t : ℝ) :
    dilate r (ray i t) = ray i (r*t) := by
  rcases le_or_gt t 0 with h | h
  · rw [ray_of_nonpos i h, dilate_zero, ray_of_nonpos i
      (mul_nonpos_of_nonneg_of_nonpos hr h)]
  · rw [ray_of_pos i h]; rfl

theorem dilate_star {r : ℝ} (hr : 0 ≤ r) (a : Apt N) (t : ℝ) :
    dilate r (a.star t) = a.star (r*t) := by
  rcases le_total t 0 with h | h
  · rw [a.star_of_nonpos h, a.star_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr h),
      dilate_ray hr, mul_neg]
  · rw [a.star_of_nonneg h, a.star_of_nonneg (mul_nonneg hr h), dilate_ray hr]

@[simp] theorem dilate_one (x : RayStar N) : dilate 1 x = x := by
  cases x
  · rfl
  · rename_i i t h
    rw [dilate, one_mul, ray_of_pos i h]

theorem dilate_dilate {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (x : RayStar N) :
    dilate r (dilate s x) = dilate (r*s) x := by
  cases x
  · rfl
  · simpa only [dilate, mul_assoc] using dilate_ray hr _ _

end RayStar

namespace Book

/-- Common dilation of horizontal and vertical placements. -/
def dilate (r : ℝ) (x : Book N) : Book N := (x.1.dilate r, r*x.2)

@[simp] theorem dilate_zero (r : ℝ) : dilate r (0 : Book N) = 0 := by
  exact Prod.ext rfl (mul_zero r)

theorem dilate_site {r : ℝ} (hr : 0 ≤ r) (a : Apt N) (x : Plane) :
    dilate r (a.site x) = a.site (r • x) := by
  simp only [dilate, Apt.site, RayStar.dilate_star hr, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]

@[simp] theorem dilate_one (x : Book N) : dilate 1 x = x :=
  Prod.ext (RayStar.dilate_one _) (one_mul _)

theorem dilate_dilate {r : ℝ} (hr : 0 ≤ r) (s : ℝ) (x : Book N) :
    dilate r (dilate s x) = dilate (r*s) x :=
  Prod.ext (RayStar.dilate_dilate hr _ _) (mul_assoc ..).symm

end Book

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
