module

public import OAI.Geometry.PlaneColoring.PolarInnerProduct
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Euclidean.Basic

/-!
# Unit circle intersections
-/

public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring.TwoCircles

variable {x y z w : ℂ}

-- Reflection in a crossing: put w = x + y - z.
theorem reflect_left : dist (x+y-z) x = dist y z := by
  rw [dist_eq_norm, dist_eq_norm, show x+y-z-x = y-z by ring]

theorem reflect_right : dist (x+y-z) y = dist x z := by
  rw [add_comm x y, reflect_left]

theorem reflect_sq :
    dist (x+y-z) z ^ 2 + dist x y ^ 2 = 2 * (dist x z ^ 2 + dist y z ^ 2) := by
  simp only [dist_eq_norm]
  rw [show x+y-z-z = (x-z)+(y-z) by ring, show x-y = (x-z)-(y-z) by ring]
  exact parallelogram_law_with_norm ℝ _ _

theorem reflect_ne (lt : dist x y < 2) (dx : dist x z = 1) (dy : dist y z = 1) :
    x+y-z ≠ z := by
  intro he
  have e := reflect_sq (x := x) (y := y) (z := z)
  rw [he, dist_self, dx, dy] at e
  nlinarith [show 0 ≤ dist x y from dist_nonneg]

theorem tangent (le : 2 ≤ dist x y) (dx : dist x z ≤ 1) (dy : dist y z ≤ 1) :
    x+y-z = z := by
  by_contra ne
  have e := reflect_sq (x := x) (y := y) (z := z)
  nlinarith [dist_pos.mpr ne, show 0 ≤ dist x z from dist_nonneg,
    show 0 ≤ dist y z from dist_nonneg]

theorem parallelogram (ne : x ≠ y) (nz : z ≠ w)
    (dx : dist x z = 1) (dy : dist y z = 1) (ex : dist x w = 1) (ey : dist y w = 1) :
    dist x y < 2 ∧ x+y-z = w := by
  have lt : dist x y < 2 := by
    by_contra! le
    apply nz
    linear_combination (tangent le ex.le ey.le)/2 - (tangent le dx.le dy.le)/2
  refine ⟨lt, Or.resolve_left ?_ (reflect_ne lt dx dy)⟩
  rw [dist_comm] at dx dy ex ey
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    Complex.finrank_real_complex ne nz dx ex (by rw [reflect_left, dist_comm, dy])
      dy ey (by rw [reflect_right, dist_comm, dx])

theorem exists_crossing (ne : x ≠ y) (lt : dist x y < 2) :
    ∃ z, dist x z = 1 ∧ dist y z = 1 := by
  let d := dist x y
  have pos : 0 < d := dist_pos.mpr ne
  let u := d⁻¹ • (y-x)
  have nu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos), ← dist_eq_norm,
      dist_comm, inv_mul_cancel₀ pos.ne']
  obtain ⟨a,ea⟩ := exists_ray_eq nu
  have dir : y-x = d • u := by rw [smul_smul, mul_inv_cancel₀ pos.ne', one_smul]
  let f (t : ℝ) := dist y (x + ray t)
  have cont : Continuous f := continuous_const.dist (continuous_const.add continuous_ray)
  have eq (t s : ℝ) (h : ray t = s • u) : f t = |d-s| := by
    unfold f
    rw [dist_eq_norm, sub_add_eq_sub_sub, dir, h, ← sub_smul,
      norm_smul, nu, mul_one, Real.norm_eq_abs]

  have i : 1 ∈ Icc (f a) (f (a+3)) := by
    change d < 2 at lt
    rw [eq a 1 (by simp [ea]), eq _ (-1) (by simp [ea])]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, (le_abs_self _).trans' (by linarith)⟩
  obtain ⟨t,-,e⟩ := intermediate_value_Icc (by linarith) cont.continuousOn i
  exact ⟨_,dist_add_ray x t,e⟩

theorem exists_two (ne : x ≠ y) (lt : dist x y < 2) :
    ∃ z w, z ≠ w ∧ dist x z = 1 ∧ dist y z = 1 ∧ dist x w = 1 ∧ dist y w = 1 := by
  obtain ⟨_,dx,dy⟩ := exists_crossing ne lt
  exact ⟨_,_,(reflect_ne lt dx dy).symm,dx,dy,
    by rw [dist_comm, reflect_left, dy], by rw [dist_comm, reflect_right, dx]⟩

end OAI.Geometry.PlaneColoring.TwoCircles
