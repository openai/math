module

public import OAI.NumberTheory.Langlands.LMS.Centered
public import OAI.NumberTheory.Langlands.LMS.BoundCore
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.Geometry.Langlands.BTDilations
public import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Some split and cone calculations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} [S.Cone] {A : Row C}

lemma dil_split {x : S A} (hx : S.Split x) {r : ℝ} (hr : 0 ≤ r) :
    S.Split (dilate r x) := by
  induction hx with
  | zero => rw [dilate_zero]; exact .zero _
  | shift _ t ih => rw [dilate_shift _ hr]; exact .shift ih _
  | act _ e ih => rw [← S.act_dilate]; exact .act ih e
  | sum _ _ h i j => rw [← S.sum_dilate]; exact .sum i j h

omit [S.Cone] in
lemma split_bound {x : S A} (hx : S.Split x) : IsScalarBound 0 x := by
  induction hx with
  | zero => exact .refl _
  | shift _ t ih => exact ih.shift t
  | act _ e ih => exact S.boundCore_act e ih
  | sum _ _ h i j => exact S.boundCore_sum h i j

lemma dil_rank (x : S A) {r : ℝ} (hr : 0 ≤ r) :
    rk (dilate r x) = r * rk x := by
  simpa [S.rk_zero] using rk_dilate x hr

lemma dil_bound {x : S A} (hx : IsScalarBound 0 x) {r : ℝ} (hr : 0 ≤ r) :
    IsScalarBound 0 (dilate r x) := by
  obtain ⟨_,l,h⟩ := hx
  have a := BTCone.dilate_mono r l
  have b := BTCone.dilate_mono r h
  rw [dilate_shift _ hr, dilate_zero] at a b
  exact .of_le a b

lemma cone_rank (x y : S A) : rk (coneAdd x y) = rk x + rk y := by
  have a := pairing_coneAdd_ge x y (shift 0 1)
  have b := pairing_coneAdd_ge x y (shift 0 (-1))
  simp [pairing_shift_right, S.rk_zero] at a b
  linarith

omit [S.Cone] in
private lemma middle (x y : S A) (f : S A → S A)
    (h : ∀ u v, dist (f u) (f v) ≤ dist u v) (hx : f x = x) (hy : f y = y) :
    f (interp x y (1/2)) = interp x y (1/2) := by
  have a : (0:ℝ) ≤ 1/2 := by norm_num
  have b : (1:ℝ)/2 ≤ 1 := by norm_num
  refine eq_interp a b ?_ ?_
  · simpa only [hx, dist_interp_left x y a b] using h (interp x y (1/2)) x
  · simpa only [hy, dist_interp_right x y a b] using h (interp x y (1/2)) y

lemma cone_bound {x y : S A} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (coneAdd x y) := by
  refine dil_bound ((hx.inf hy).of_mem (hx.sup hy) ?_ ?_) (by norm_num)
  · exact sup_eq_left.mp (middle x y (· ⊔ _) (fun _ _ => BTMetric.dist_sup_right_le ..)
      (sup_eq_left.mpr inf_le_left) (sup_eq_left.mpr inf_le_right))
  · exact inf_eq_left.mp (middle x y (· ⊓ _) (fun _ _ => BTMetric.dist_inf_right_le ..)
      (inf_eq_left.mpr le_sup_left) (inf_eq_left.mpr le_sup_right))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
