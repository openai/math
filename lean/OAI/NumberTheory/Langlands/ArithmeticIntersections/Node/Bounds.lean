module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMS.Cross
import OAI.NumberTheory.Langlands.LMS.ShearLe
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.BTMetric

/-! Scalar bounded points, including in cones. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C]

section
variable {S : LMS C} {A B : Row C} {x : S A} {y : S B}

theorem bound_act (hx : IsScalarBound 0 x) (e : A.Iso B) :
    IsScalarBound 0 (S.act e x) := by
  obtain ⟨t, l, u⟩ := hx
  use t
  simpa only [S.act_shift, S.act_zero] using And.intro (S.act_mono e l) (S.act_mono e u)

theorem bound_sum (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) (h : A.Same B) :
    IsScalarBound 0 (S.sum h x y) := by
  obtain ⟨s, lx, ux⟩ := hx
  obtain ⟨t, ly, uy⟩ := hy
  use max s t
  constructor
  · rw [← S.sum_zero_zero h, ← S.sum_shift]
    exact S.sum_mono h ((shift_mono_right _ (neg_le_neg (le_max_left ..))).trans lx)
      ((shift_mono_right _ (neg_le_neg (le_max_right ..))).trans ly)
  · rw [← S.sum_zero_zero h, ← S.sum_shift]
    exact S.sum_mono h (ux.trans (shift_mono_right _ (le_max_left ..)))
      (uy.trans (shift_mono_right _ (le_max_right ..)))

theorem bound_mul (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (S.mul x y) := by
  obtain ⟨s, lx, ux⟩ := hx
  obtain ⟨t, ly, uy⟩ := hy
  use s + t
  simpa only [S.shift_mul_shift, S.mul_zero_zero, neg_add] using
    And.intro (S.mul_mono lx ly) (S.mul_mono ux uy)

end

variable {S T : LMS C} {A : Row C} {x y : S A}

theorem bound_solar (hx : IsScalarBound 0 x) (e : S.Solar T) :
    IsScalarBound 0 (e x) := by
  obtain ⟨t, l, u⟩ := hx
  use t
  simpa only [e.map_shift, e.map_zero] using
    And.intro (e.monotone _ l) (e.monotone _ u)

theorem bound_split (hx : S.Split x) : IsScalarBound 0 x := by
  induction hx with
  | zero => exact .refl _
  | shift _ _ ih => exact ih.shift _
  | act _ _ ih => exact bound_act ih _
  | sum _ _ _ ix iy => exact bound_sum ix iy _

theorem interp_mono_lms {x' y' : S A} (hx : x ≤ x') (hy : y ≤ y') (t : ℝ) :
    interp x y t ≤ interp x' y' t := by
  rw [← S.shear_sum_eq_iff] at hx hy ⊢
  rw [S.sum_interp, S.act_interp, hx, hy]

theorem bound_interp (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) (t : ℝ) :
    IsScalarBound 0 (interp x y t) := by
  obtain ⟨r, lx, ux⟩ := hx
  obtain ⟨s, ly, uy⟩ := hy
  use max r s
  constructor
  · rw [← interp_self (shift _ _) t]
    exact interp_mono_lms ((shift_mono_right _ (neg_le_neg (le_max_left ..))).trans lx)
      ((shift_mono_right _ (neg_le_neg (le_max_right ..))).trans ly) _
  · rw [← interp_self (shift _ _) t]
    exact interp_mono_lms (ux.trans (shift_mono_right _ (le_max_left ..)))
      (uy.trans (shift_mono_right _ (le_max_right ..))) _

variable [S.Cone]

theorem bound_dilate (hx : IsScalarBound 0 x) (r : ℝ) : IsScalarBound 0 (dilate r x) := by
  rw [← dilate_clamp]
  generalize h : max r 0 = u
  have hu : 0 ≤ u := h ▸ le_max_right ..
  have hh (t) : shift (0 : S A) (u * t) = dilate u (shift 0 t) := by
    apply IsRadialPoint.eq _ hu
    unfold IsRadialPoint
    rw [BTMetric.dist_shift_self, BTMetric.dist_shift_self, BTMetric.dist_shift_shift_self,
      abs_mul, abs_of_nonneg hu, ← sub_one_mul, abs_mul]
    constructor <;> ring
  obtain ⟨t, l, v⟩ := hx
  apply IsScalarBound.of_le (s := u * -t) (t := u * t)
  · rw [hh]; exact BTCone.dilate_mono _ l
  · rw [hh]; exact BTCone.dilate_mono _ v

theorem bound_add (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (coneAdd x y) :=
  bound_dilate (bound_interp hx hy _) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
