module

public import OAI.Geometry.Langlands.Rescaled.LanglandsRescaled
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Metric rescaling in CAT(0) spaces
-/

public section

namespace OAI.Geometry.Langlands.Rescaled

open NumberTheory.Langlands

variable {c : PosReal} {X : Type*} [MetricSpace X]

instance [CAT0 X] : CAT0 (Rescaled c X) where
  comparison x y t ht ht' := by
    obtain ⟨p, hp⟩ := CAT0.comparison x.val y.val t ht ht'
    refine ⟨⟨p⟩, fun z => ?_⟩
    simp only [dist_eq]
    linear_combination (c : ℝ) ^ 2 * hp z.val

@[simp] lemma val_interp [CAT0 X] (x y : Rescaled c X) (t : ℝ) :
    (interp x y t).val = interp x.val y.val t := by
  rw [← interp_clamp x y, ← interp_clamp x.val y.val]
  have h : 0 ≤ max 0 (min t 1) := le_max_left ..
  have k : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right ..)
  apply eq_interp h k
  · exact (mul_left_cancel₀ c.property.ne'
      ((dist_interp_left x y h k).trans (mul_left_comm ..))).le
  · exact (mul_left_cancel₀ c.property.ne'
      ((dist_interp_right x y h k).trans (mul_left_comm ..))).le

variable [Zero X]

lemma isRadialPoint_mk {x : Rescaled c X} {p : X} {r : ℝ} (h : IsRadialPoint x.val r p) :
    IsRadialPoint x r ⟨p⟩ := by
  constructor
  · simp only [dist_eq, val_zero, h.1]
    exact mul_left_comm ..
  · simp only [dist_eq, val_zero, h.2]
    exact mul_left_comm ..

instance [CAT0Cone X] : CAT0Cone (Rescaled c X) where
  similar x y t h k := by
    rw [dist_eq, dist_eq x, val_interp, val_interp, val_zero, CAT0Cone.similar _ _ _ h k]
    exact mul_left_comm ..
  radial x r h := ⟨_, isRadialPoint_mk (isRadialPoint_dilate x.val h)⟩

@[simp] lemma pairing_eq (x y : Rescaled c X) :
    pairing x y = (c : ℝ) ^ 2 * pairing x.val y.val := by
  simp only [pairing, dist_eq, val_zero]
  ring

variable [CAT0Cone X]

@[simp] lemma val_dilate (x : Rescaled c X) (r : ℝ) : (dilate r x).val = dilate r x.val := by
  rw [← dilate_clamp r x, ← dilate_clamp r x.val]
  have h : 0 ≤ max r 0 := le_max_right ..
  rw [← (isRadialPoint_mk (isRadialPoint_dilate x.val h)).eq h]

@[simp] lemma val_coneAdd (x y : Rescaled c X) :
    (coneAdd x y).val = coneAdd x.val y.val := by
  rw [coneAdd, val_dilate, val_interp, coneAdd]

end OAI.Geometry.Langlands.Rescaled
