module

public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.NumberTheory.Langlands.CenterDefs
import OAI.NumberTheory.Langlands.CAT0Projection
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Consequences of submodularity of squared distance

* Metric projection onto a complete convex sublattice closed under translation
  is monotone; thus being rank and shift preserving it also contracts tails.
* On cones the pairing is supermodular in each argument.
-/

public section

namespace OAI.NumberTheory.Langlands.BTMetric

variable {X : Type*} [MetricSpace X] [Lattice X] [Ranked X] [BT X]
    [BTMetric X]

section Projection

variable [CAT0 X] {s : Set X}

structure IsSlice (s : Set X) : Prop where
  nonempty : s.Nonempty
  complete : IsComplete s
  convex : GeoConvex s
  sup {x y} : x ∈ s → y ∈ s → x ⊔ y ∈ s
  inf {x y} : x ∈ s → y ∈ s → x ⊓ y ∈ s
  shift_mem {x} : x ∈ s → ∀ t, shift x t ∈ s

namespace IsSlice

variable (h : IsSlice s)
include h

omit [BTMetric X] in
theorem proj (x : X) : IsGeoProj s x (geoProj s x) :=
  h.convex.isGeoProj h.complete h.nonempty x

theorem mono : Monotone (geoProj s) := by
  intro x y e
  rw [← sup_eq_right, ← dist_eq_zero, ← sq_eq_zero_iff]
  have g := dist_sup_add_dist_inf x y (geoProj s x) (geoProj s y)
  rw [sup_eq_right.mpr e, inf_eq_left.mpr e] at g
  have g₁ := pow_le_pow_left₀ dist_nonneg
    ((h.proj x).min (h.inf (h.proj x).mem (h.proj y).mem)) 2
  have g₂ := (h.proj y).obtuse _ (h.sup (h.proj x).mem (h.proj y).mem)
  rw [dist_comm]
  apply le_antisymm _ (sq_nonneg _)
  linear_combination g + g₁ + g₂

theorem rk_geoProj (x : X) : rk (geoProj s x) = rk x := by
  have g (t : ℝ) := (h.proj x).obtuse _ (h.shift_mem (h.proj x).mem t)
  simp only [dist_shift_right_sq, dist_self] at g
  linarith only [g 1, g (-1)]

theorem geoProj_shift (x : X) (t : ℝ) :
    geoProj s (shift x t) = shift (geoProj s x) t := by
  symm
  apply IsGeoProj.eq
  refine ⟨h.shift_mem (h.proj x).mem _, fun y hy => ?_⟩
  have g := (h.proj x).obtuse _ (h.shift_mem hy (-t))
  have e (z : X) : dist z (shift y (-t)) = dist (shift z t) y := by
    rw [← dist_shift_shift _ _ t, shift_shift, neg_add_cancel, shift_zero]
  simpa only [dist_shift_shift, e] using g

theorem gap_le (x y : X) : gap (geoProj s x) (geoProj s y) ≤ gap x y := by
  rw [gap_eq, gap_eq, h.rk_geoProj, ← h.rk_geoProj (x ⊔ y)]
  exact sub_le_sub (rk_mono (sup_le (h.mono le_sup_left) (h.mono le_sup_right))) le_rfl

theorem sqGap_le (x y : X) : sqGap (geoProj s x) (geoProj s y) ≤ sqGap x y :=
  sqGap_le_of_gap_le fun t _ => by rw [← h.geoProj_shift]; exact h.gap_le ..

theorem tail₂_le (x y : X) (t : ℝ) : tail₂ (geoProj s x) (geoProj s y) t ≤ tail₂ x y t := by
  unfold tail₂
  rw [← h.geoProj_shift, ← h.geoProj_shift]
  exact Real.sqrt_le_sqrt (add_le_add (h.sqGap_le ..) (h.sqGap_le ..))

end IsSlice
end Projection

/-! ## Pairing -/

variable [Zero X] [CAT0Cone X]

theorem pairing_supermod_left (x y z : X) :
    pairing x z + pairing y z ≤ pairing (x ⊔ y) z + pairing (x ⊓ y) z := by
  by_contra! h
  -- Test the squared distance against tz for t arbitrarily large,
  -- which makes the error term independent of t.
  let a := pairing x z + pairing y z - (pairing (x ⊔ y) z + pairing (x ⊓ y) z)
  have ha : 0 < 2 * a := mul_pos (by norm_num) (sub_pos.mpr h)
  let t := (dist x 0 ^ 2 + dist y 0 ^ 2 + 1) / (2 * a)
  have ht : 0 ≤ t := div_nonneg (by positivity) ha.le
  have g := dist_sup_add_dist_inf x y (dilate t z) (dilate t z)
  rw [sup_idem, inf_idem] at g
  simp only [dist_sq_eq _ (dilate t z), pairing_dilate_right _ _ ht] at g
  have e : t * (2 * a) = dist x 0 ^ 2 + dist y 0 ^ 2 + 1 := div_mul_cancel₀ _ ha.ne'
  unfold a at e
  linarith only [g, e, sq_nonneg (dist (x ⊔ y) 0), sq_nonneg (dist (x ⊓ y) 0)]

theorem pairing_supermod_right (x y z : X) :
    pairing x y + pairing x z ≤ pairing x (y ⊔ z) + pairing x (y ⊓ z) := by
  rw [pairing_comm, pairing_comm x, pairing_comm x, pairing_comm x]
  exact pairing_supermod_left y z x

end OAI.NumberTheory.Langlands.BTMetric
