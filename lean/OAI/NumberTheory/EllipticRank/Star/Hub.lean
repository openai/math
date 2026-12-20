module

public import OAI.NumberTheory.RankCircuits.Scene.Ballast

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

/-- A star of rays with directions `ρ`. -/
@[ext] structure Hub (ρ : Type) [Zero ρ] where
  radius : ℝ
  dir : ρ
  radius_nonneg : 0 ≤ radius
  dir_zero : radius = 0 → dir = 0

namespace Hub

variable {ρ : Type} [Zero ρ]

instance : Zero (Hub ρ) := ⟨⟨0, 0, le_rfl, fun _ => rfl⟩⟩

@[simp] theorem radius_zero : (0 : Hub ρ).radius = 0 := rfl

theorem radius_eq_zero {x : Hub ρ} : x.radius = 0 ↔ x = 0 :=
  ⟨fun h => Hub.ext h (x.dir_zero h), fun h => by rw [h, radius_zero]⟩

theorem radius_pos {x : Hub ρ} (h : x ≠ 0) : 0 < x.radius :=
  x.radius_nonneg.lt_of_ne (Ne.symm (mt radius_eq_zero.mp h))

/-- Clamp nonpositive argument to 0. -/
def ray (r : ρ) (t : ℝ) : Hub ρ :=
  if h : 0 < t then ⟨t, r, h.le, fun g => False.elim (h.ne' g)⟩ else 0

@[simp] theorem ray_zero (r : ρ) : ray r 0 = 0 := by simp [ray]

theorem radius_ray (r : ρ) {t : ℝ} (h : 0 ≤ t) : (ray r t).radius = t := by
  rcases h.eq_or_lt with e|e
  · subst t; simp
  simp [ray, e]

theorem dir_ray (r : ρ) {t : ℝ} (h : 0 < t) : (ray r t).dir = r := by simp [ray, h]

@[simp] theorem ray_radius (x : Hub ρ) : ray x.dir x.radius = x := by
  by_cases h : x = 0
  · simp [h]
  exact Hub.ext (radius_ray _ x.radius_nonneg) (dir_ray _ (radius_pos h))

instance : SMul ℝ (Hub ρ) := ⟨fun t x => ray x.dir (t * x.radius)⟩

@[simp] theorem smul_zero (t : ℝ) : t • (0 : Hub ρ) = 0 :=
  show ray _ (t * 0) = 0 by simp

instance : SMulZeroClass ℝ (Hub ρ) where smul_zero := smul_zero

theorem smul_ray (a : ℝ) (r : ρ) {t : ℝ} (ht : 0 ≤ t) :
    a • ray r t = ray r (a * t) := by
  rcases ht.eq_or_lt with e|e
  · subst t; simp
  show ray (ray r t).dir (a * (ray r t).radius) = _
  rw [dir_ray _ e, radius_ray _ e.le]

open scoped Classical in
instance : Dist (Hub ρ) :=
  ⟨fun x y => if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius⟩

open scoped Classical in
theorem dist_eq (x y : Hub ρ) :
    dist x y = if x.dir = y.dir then |x.radius - y.radius| else x.radius + y.radius := rfl

theorem dist_zero (x : Hub ρ) : dist x 0 = x.radius := by
  simp [dist_eq, abs_of_nonneg x.radius_nonneg]

theorem dist_swap (x y : Hub ρ) : dist x y = dist y x := by
  rw [dist_eq, dist_eq]
  split_ifs with h h' h'
  · exact abs_sub_comm _ _
  · exact (h' h.symm).elim
  · exact (h h'.symm).elim
  · exact add_comm _ _

theorem abs_le_dist (x y : Hub ρ) : |x.radius - y.radius| ≤ dist x y := by
  rw [dist_eq]; split
  · exact le_rfl
  · rw [abs_le]
    constructor <;> linarith [x.radius_nonneg, y.radius_nonneg]

instance : MetricSpace (Hub ρ) where
  dist_comm := dist_swap
  dist_self x := by simp [dist_eq]
  dist_triangle x y z := by
    rw [dist_eq x z]; split
    · exact (abs_sub_le _ y.radius _).trans (add_le_add (abs_le_dist ..) (abs_le_dist ..))
    rename_i hz
    by_cases h : x.dir = y.dir
    · have f : y.dir ≠ z.dir := h ▸ hz
      rw [dist_eq y z, ite_eq_right f]
      linarith [(abs_le.mp (abs_le_dist x y)).2]
    · rw [dist_eq x y, ite_eq_right h]
      linarith [(abs_le.mp (abs_le_dist y z)).1]
  eq_of_dist_eq_zero {x y} := by
    rw [dist_eq]; split
    · rename_i h
      exact fun e => Hub.ext (sub_eq_zero.mp (abs_eq_zero.mp e)) h
    · intro e
      obtain ⟨h,g⟩ := (add_eq_zero_iff_of_nonneg x.radius_nonneg y.radius_nonneg).mp e
      rw [radius_eq_zero.mp h, radius_eq_zero.mp g]

theorem dist_ray (r : ρ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (ray r t) (ray r u) = |t - u| := by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu, abs_of_nonneg hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht, abs_of_nonneg ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu]

theorem dist_ray_ne {r s : ρ} (h : r ≠ s) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (ray r t) (ray s u) = t + u := by
  rcases ht.eq_or_lt with e|a
  · subst t; rw [dist_comm]; simp [dist_zero, radius_ray _ hu]
  rcases hu.eq_or_lt with e|b
  · subst u; simp [dist_zero, radius_ray _ ht]
  simp [dist_eq, dir_ray _ a, dir_ray _ b, radius_ray _ ht, radius_ray _ hu, h]

/-- Apartment line positive ray r, negative s. Isometric if r ≠ s. -/
def line (r s : ρ) (t : ℝ) : Hub ρ := if 0 ≤ t then ray r t else ray s (-t)

theorem line_nonneg (r s : ρ) {t : ℝ} (ht : 0 ≤ t) : line r s t = ray r t := ite_eq_left ht

@[simp] theorem line_zero (r s : ρ) : line r s 0 = 0 := by simp [line]

theorem line_nonpos (r s : ρ) {t : ℝ} (ht : t ≤ 0) : line r s t = ray s (-t) := by
  rcases ht.eq_or_lt with e|a
  · simp [e]
  exact ite_eq_right a.not_ge

theorem line_neg (r s : ρ) (t : ℝ) : line r s (-t) = line s r t := by
  rcases le_total 0 t with h|h
  · rw [line_nonpos _ _ (neg_nonpos.mpr h), line_nonneg _ _ h, neg_neg]
  · rw [line_nonneg _ _ (neg_nonneg.mpr h), line_nonpos _ _ h]

theorem smul_line {a : ℝ} (ha : 0 ≤ a) (r s : ρ) (t : ℝ) :
    a • line r s t = line r s (a * t) := by
  rcases le_total 0 t with h|h
  · rw [line_nonneg _ _ h, line_nonneg _ _ (mul_nonneg ha h), smul_ray _ _ h]
  · rw [line_nonpos _ _ h, line_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos ha h),
      smul_ray _ _ (neg_nonneg.mpr h), mul_neg]

theorem isometry_line {r s : ρ} (h : r ≠ s) : Isometry (line r s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq]
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [line_nonneg _ _ hx, line_nonneg _ _ hy, dist_ray _ hx hy]
  · rw [line_nonneg _ _ hx, line_nonpos _ _ hy, dist_ray_ne h hx (by simpa using hy),
      abs_of_nonneg (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonneg _ _ hy, dist_ray_ne h.symm (by simpa using hx) hy,
      abs_of_nonpos (by linarith)]
    ring
  · rw [line_nonpos _ _ hx, line_nonpos _ _ hy,
      dist_ray _ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)]
    rw [show -x - -y = -(x-y) by ring, abs_neg]

/-- Any pair lies in one such line. -/
theorem pair_line [Nontrivial ρ] (x y : Hub ρ) :
    ∃ r s : ρ, r ≠ s ∧ (∃ t, line r s t = x) ∧ ∃ t, line r s t = y := by
  have hx (s : ρ) : ∃ t, line x.dir s t = x :=
    ⟨x.radius, by rw [line_nonneg _ _ x.radius_nonneg, ray_radius]⟩
  by_cases h : x.dir = y.dir
  · obtain ⟨s,hs⟩ := exists_ne x.dir
    refine ⟨_,_,hs.symm,hx s,y.radius,?_⟩
    rw [line_nonneg _ _ y.radius_nonneg, h, ray_radius]
  refine ⟨_,_,h,hx _,-y.radius,?_⟩
  rw [line_neg, line_nonneg _ _ y.radius_nonneg, ray_radius]

end Hub

abbrev Ray := Fin 3
abbrev Tripod := Hub Ray

end OAI.NumberTheory.EllipticRank.Star
