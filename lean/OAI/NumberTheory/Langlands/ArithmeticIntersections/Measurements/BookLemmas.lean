module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Book

/-! Geometry of the book. -/

@[expose] public section
noncomputable section

open Set
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {N : Type*}

namespace RayStar

theorem center_eq_zero : (center : RayStar N) = 0 := rfl

@[simp] theorem radius_zero : radius (0 : RayStar N) = 0 := rfl

@[simp] theorem radius_tip (i : N) (r : ℝ) (hr) : radius (tip i r hr) = r := rfl

@[simp] theorem radius_nonneg (x : RayStar N) : 0 ≤ radius x := by
  rw [← dist_zero]; exact dist_nonneg

@[simp] theorem radius_eq_zero {x : RayStar N} : radius x = 0 ↔ x = 0 := by
  rw [← dist_zero, dist_eq_zero]

@[simp] theorem height_zero (i : N) : height i 0 = 0 := rfl

@[simp] theorem height_tip_self (i : N) (r : ℝ) (hr) : height i (tip i r hr) = r := by
  simp [height]

theorem height_tip_ne {i j : N} (h : i ≠ j) (r : ℝ) (hr) : height i (tip j r hr) = -r := by
  simp [height, h]

@[simp] theorem abs_height (i : N) (x : RayStar N) : |height i x| = x.radius := by
  cases x with
  | center => simp [center_eq_zero]
  | tip j r hr =>
    by_cases h : i = j
    · subst j; rw [height_tip_self, abs_of_pos hr, radius_tip]
    · rw [height_tip_ne h, abs_neg, abs_of_pos hr, radius_tip]

theorem ray_of_pos (i : N) {r : ℝ} (hr : 0 < r) : ray i r = tip i r hr := dite_eq_left hr

theorem ray_of_nonpos (i : N) {r : ℝ} (hr : r ≤ 0) : ray i r = 0 := dite_eq_right hr.not_gt

@[simp] theorem ray_zero (i : N) : ray i 0 = 0 := ray_of_nonpos i le_rfl

@[simp] theorem radius_ray (i : N) (r : ℝ) : radius (ray i r) = max r 0 := by
  rcases le_or_gt r 0 with h | h
  · rw [ray_of_nonpos i h, radius_zero, max_eq_right h]
  · rw [ray_of_pos i h, radius_tip, max_eq_left h.le]

@[simp] theorem height_ray (i : N) (r : ℝ) : height i (ray i r) = max r 0 := by
  rcases le_or_gt r 0 with h | h
  · rw [ray_of_nonpos i h, height_zero, max_eq_right h]
  · rw [ray_of_pos i h, height_tip_self, max_eq_left h.le]

theorem height_ray_ne {i j : N} (h : i ≠ j) (r : ℝ) : height i (ray j r) = -max r 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ray_of_nonpos j hr, height_zero, max_eq_right hr, neg_zero]
  · rw [ray_of_pos j hr, height_tip_ne h, max_eq_left hr.le]

/-- A ray is isometric in nonnegative radius. -/
@[simp] theorem dist_ray (i : N) (r s : ℝ) :
    dist (ray i r) (ray i s) = |max r 0 - max s 0| := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ray_of_nonpos i hr, zero_dist, radius_ray, max_eq_right hr, zero_sub, abs_neg,
      abs_of_nonneg (le_max_right _ _)]
  rcases le_or_gt s 0 with hs | hs
  · rw [ray_of_nonpos i hs, dist_zero, radius_ray, max_eq_right hs, sub_zero,
      abs_of_nonneg (le_max_right _ _)]
  rw [ray_of_pos i hr, ray_of_pos i hs, dist_tip_self, max_eq_left hr.le, max_eq_left hs.le]

theorem dist_ray_ne {i j : N} (h : i ≠ j) (r s : ℝ) :
    dist (ray i r) (ray j s) = max r 0 + max s 0 := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ray_of_nonpos i hr, zero_dist, radius_ray, max_eq_right hr, zero_add]
  rcases le_or_gt s 0 with hs | hs
  · rw [ray_of_nonpos j hs, dist_zero, radius_ray, max_eq_right hs, add_zero]
  rw [ray_of_pos i hr, ray_of_pos j hs, dist_tip_ne h, max_eq_left hr.le, max_eq_left hs.le]

theorem lipschitzWith_radius : LipschitzWith 1 (radius (N := N)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← dist_zero, ← dist_zero, NNReal.coe_one, one_mul]
  exact abs_dist_sub_le _ _ _

theorem lipschitzWith_height (i : N) : LipschitzWith 1 (height i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_height_sub_le i x y

theorem lipschitzWith_ray (i : N) : LipschitzWith 1 (ray i) := by
  refine LipschitzWith.of_dist_le_mul fun r s => ?_
  rw [dist_ray, ← Real.dist_eq]
  exact (LipschitzWith.id.max_const 0).dist_le_mul _ _

theorem continuous_radius : Continuous (radius (N := N)) := lipschitzWith_radius.continuous

theorem continuous_height (i : N) : Continuous (height i) := (lipschitzWith_height i).continuous

theorem continuous_ray (i : N) : Continuous (ray i) := (lipschitzWith_ray i).continuous

end RayStar

namespace Book

@[simp] theorem distE_self (x : Book N) : distE x x = 0 := by simp [distE]

theorem distE_comm (x y : Book N) : distE x y = distE y x := by
  unfold distE
  rw [dist_comm, sub_sq_comm]

theorem distE_nonneg (x y : Book N) : 0 ≤ distE x y := Real.sqrt_nonneg _

theorem dist_le_distE (x y : Book N) : dist x y ≤ distE x y := by
  rw [Prod.dist_eq, Real.dist_eq, ← Real.sqrt_sq dist_nonneg,
    ← Real.sqrt_sq_eq_abs]
  exact max_le (Real.sqrt_le_sqrt <| le_add_of_nonneg_right (sq_nonneg _))
    (Real.sqrt_le_sqrt <| le_add_of_nonneg_left (sq_nonneg _))

@[simp] theorem distE_eq_zero {x y : Book N} : distE x y = 0 ↔ x = y := by
  constructor
  · intro h
    exact dist_eq_zero.mp (le_antisymm ((dist_le_distE x y).trans_eq h) dist_nonneg)
  · rintro rfl; exact distE_self _

@[simp] theorem distE_fiber (h : RayStar N) (t u : ℝ) :
    distE (h,t) (h,u) = |t-u| := by simp [distE, Real.sqrt_sq_eq_abs]

@[simp] theorem distE_horizontal (h k : RayStar N) (t : ℝ) :
    distE (h,t) (k,t) = dist h k := by simp [distE, Real.sqrt_sq dist_nonneg]

theorem continuous_distE :
    Continuous fun xy : Book N × Book N => distE xy.1 xy.2 := by
  unfold distE
  fun_prop

/-- Nonexpansivity of mapping horizontally to the line. -/
theorem dist_horizontal_le (x y : Book N) {u v : ℝ} (h : |u - v| ≤ dist x.1 y.1) :
    dist (⟨u, x.2⟩ : ℂ) (⟨v, y.2⟩ : ℂ) ≤ distE x y := by
  simpa only [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, ← sq] using
    (show Real.sqrt ((u - v)^2 + (x.2 - y.2)^2) ≤ distE x y from
      Real.sqrt_le_sqrt <| add_le_add_left (sq_le_sq.mpr (h.trans (le_abs_self _))) _)

theorem distE_triangle (x y z : Book N) : distE x z ≤ distE x y + distE y z := by
  let f (w : Book N) : ℂ := ⟨dist w.1 z.1, w.2⟩
  have eq : dist (f x) (f z) = distE x z := by
    simp only [f, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, ← sq, dist_self, sub_zero, distE]
  rw [← eq]
  refine (dist_triangle _ (f y) _).trans (add_le_add ?_ ?_)
  all_goals exact dist_horizontal_le _ _ (abs_dist_sub_le _ _ _)

end Book

namespace Apt
open RayStar

/-- Opposite orientation. -/
def swap (a : Apt N) : Apt N := ⟨a.pos, a.neg, a.ne.symm⟩

@[simp] theorem swap_swap (a : Apt N) : a.swap.swap = a := rfl
@[simp] theorem swap_pos (a : Apt N) : a.swap.pos = a.neg := rfl
@[simp] theorem swap_neg (a : Apt N) : a.swap.neg = a.pos := rfl

variable (a : Apt N)

theorem star_of_nonneg {r : ℝ} (hr : 0 ≤ r) : a.star r = ray a.pos r :=
  ite_eq_right hr.not_gt

theorem star_of_nonpos {r : ℝ} (hr : r ≤ 0) : a.star r = ray a.neg (-r) := by
  rcases hr.eq_or_lt with rfl | h
  · simp
  · exact ite_eq_left h

@[simp] theorem swap_star (r : ℝ) : a.swap.star r = a.star (-r) := by
  rcases le_total r 0 with h | h
  · rw [star_of_nonpos _ h, star_of_nonneg _ (neg_nonneg.mpr h), swap_neg]
  · rw [star_of_nonneg _ h, star_of_nonpos _ (neg_nonpos.mpr h), neg_neg, swap_pos]

@[simp] theorem height_pos_star (r : ℝ) : height a.pos (a.star r) = r := by
  rcases le_total r 0 with h | h
  · rw [star_of_nonpos _ h, height_ray_ne a.ne.symm, max_eq_left (neg_nonneg.mpr h), neg_neg]
  · rw [star_of_nonneg _ h, height_ray, max_eq_left h]

@[simp] theorem height_neg_star (r : ℝ) : height a.neg (a.star r) = -r := by
  simpa only [swap_pos, swap_star, neg_neg] using height_pos_star a.swap (-r)

@[simp] theorem radius_star (r : ℝ) : radius (a.star r) = |r| := by
  rw [← abs_height a.pos, height_pos_star]

@[simp] theorem dist_star (r s : ℝ) : dist (a.star r) (a.star s) = |r - s| := by
  rcases le_total r 0 with hr | hr <;> rcases le_total s 0 with hs | hs
  · rw [star_of_nonpos _ hr, star_of_nonpos _ hs, dist_ray,
      max_eq_left (neg_nonneg.mpr hr), max_eq_left (neg_nonneg.mpr hs),
      neg_sub_neg, abs_sub_comm]
  · rw [star_of_nonpos _ hr, star_of_nonneg _ hs, dist_ray_ne a.ne,
      max_eq_left (neg_nonneg.mpr hr), max_eq_left hs,
      abs_of_nonpos (sub_nonpos.mpr (hr.trans hs)), neg_sub, add_comm, sub_eq_add_neg]
  · rw [star_of_nonneg _ hr, star_of_nonpos _ hs, dist_ray_ne a.ne.symm,
      max_eq_left hr, max_eq_left (neg_nonneg.mpr hs),
      abs_of_nonneg (sub_nonneg.mpr (hs.trans hr)), sub_eq_add_neg]
  · rw [star_of_nonneg _ hr, star_of_nonneg _ hs, dist_ray, max_eq_left hr, max_eq_left hs]

theorem isometry_star : Isometry a.star :=
  .of_dist_eq fun _ _ => by rw [dist_star, Real.dist_eq]

theorem continuous_star : Continuous a.star := a.isometry_star.continuous

theorem injective_star : Function.Injective a.star := a.isometry_star.injective

@[simp] theorem distE_site (z w : Plane) :
    Book.distE (a.site z) (a.site w) = dist z w := by
  simp only [Book.distE, site, dist_star, sq_abs, Complex.dist_eq, Complex.norm_def,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq]

theorem lipschitzWith_site : LipschitzWith 1 a.site := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul, ← distE_site a]
  exact Book.dist_le_distE _ _

theorem continuous_site : Continuous a.site := a.lipschitzWith_site.continuous

theorem injective_site : Function.Injective a.site := fun z w h =>
  dist_eq_zero.mp <| by rw [← distE_site a, h, Book.distE_self]

theorem ray_pos_mem_range_star (r : ℝ) : ray a.pos r ∈ range a.star := by
  rcases le_total r 0 with h | h
  · exact ⟨0, by rw [ray_of_nonpos _ h, star_zero]⟩
  · exact ⟨r, star_of_nonneg _ h⟩

theorem ray_neg_mem_range_star (r : ℝ) : ray a.neg r ∈ range a.star := by
  obtain ⟨s, hs⟩ := ray_pos_mem_range_star a.swap r
  rw [swap_star, swap_pos] at hs
  exact ⟨_, hs⟩

@[simp] theorem mem_range_site {x : Book N} :
    x ∈ range a.site ↔ x.1 ∈ range a.star := by
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z.re, rfl⟩
  · rintro ⟨r, hr⟩; exact ⟨⟨r, x.2⟩, Prod.ext hr rfl⟩

end Apt

open RayStar

theorem RayStar.exists_ray_eq [Nonempty N] (x : RayStar N) :
    ∃ i : N, ray i x.radius = x := by
  cases x with
  | center =>
    obtain ⟨i⟩ := ‹Nonempty N›
    exact ⟨i, ray_zero _⟩
  | tip i r hr => exact ⟨i, ray_of_pos _ hr⟩

variable [Nontrivial N]

theorem Apt.exists_pos_eq (i : N) : ∃ a : Apt N, a.pos = i := by
  obtain ⟨j, h⟩ := exists_ne i
  exact ⟨⟨j, i, h⟩, rfl⟩

instance : Nonempty (Apt N) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  obtain ⟨a, _⟩ := Apt.exists_pos_eq i
  exact ⟨a⟩

theorem RayStar.exists_apt (x y : RayStar N) :
    ∃ a : Apt N, x ∈ range a.star ∧ y ∈ range a.star := by
  obtain ⟨i, hi⟩ := x.exists_ray_eq
  obtain ⟨j, hj⟩ := y.exists_ray_eq
  rw [← hi, ← hj]
  by_cases h : i = j
  · subst j
    obtain ⟨a, rfl⟩ := Apt.exists_pos_eq i
    exact ⟨a, a.ray_pos_mem_range_star _, a.ray_pos_mem_range_star _⟩
  · let a : Apt N := ⟨i, j, h⟩
    exact ⟨a, a.ray_neg_mem_range_star _, a.ray_pos_mem_range_star _⟩

theorem Book.exists_apt (x y : Book N) :
    ∃ a : Apt N, x ∈ range a.site ∧ y ∈ range a.site := by
  simp only [Apt.mem_range_site]
  exact RayStar.exists_apt x.1 y.1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
