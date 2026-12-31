module

public import OAI.NumberTheory.Langlands.Score2.ScoreBT
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Negative and positive halves interpolate isometrically under the sun

In a BT lattice, distance between lattice-comparable points dominates
the quadrature of distances through any intermediate point.
For rays from the negative and positive halves of the same score this
is sharp through zero. Consequently even contracting specialization
preserves the distance across those halves and commutes with that
particular interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Hinge

variable {X : Type}
  [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
open BTMetric

theorem obtuse {x y z : X} (hx : x ≤ y) (hz : y ≤ z) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  have h := BTMetric.dist_sup_add_dist_inf x y z y
  simpa [sup_eq_right.mpr hx, inf_eq_left.mpr hx, sup_eq_left.mpr hz, inf_eq_right.mpr hz,
    add_comm] using h


private theorem sup_norm (x y : X) : dist (x ⊔ y) y ^ 2 = sqGap x y := by
  rw [BTMetric.dist_sq, sqGap_sup_of_le x le_rfl, sqGap_eq_zero.mpr le_sup_right, add_zero]

private theorem inf_norm (x y : X) : dist (x ⊓ y) y ^ 2 = sqGap y x := by
  rw [BTMetric.dist_sq, sqGap_inf_of_le x le_rfl, sqGap_eq_zero.mpr inf_le_right, zero_add]

section
variable [Zero X]

theorem two_halves (x : X) :
    dist (x ⊓ 0) 0 ^ 2 + dist (x ⊔ 0) 0 ^ 2 = dist x 0 ^ 2 := by
  rw [sup_norm, inf_norm, BTMetric.dist_sq, add_comm]

section
variable [CAT0Cone X]

omit [Lattice X] [Ranked X] [BT X] [BTMetric X] in
private theorem twice (x y : X) (h : dist y x ^ 2 + dist y 0 ^ 2 = dist x 0 ^ 2) :
    dist x (dilate 2 y) = dist x 0 := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  have e := dist_dilate_sq x y zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
  rw [one_dilate] at e
  rw [dist_comm y x, dist_sq_eq] at h
  rw [e]; linarith

theorem twice_low (x : X) : dist x (dilate 2 (x ⊓ 0)) = dist x 0 := by
  apply twice
  rw [inf_norm x 0, inf_comm, inf_norm, BTMetric.dist_sq]

theorem twice_high (x : X) : dist x (dilate 2 (x ⊔ 0)) = dist x 0 := by
  apply twice
  rw [sup_norm x 0, sup_comm, sup_norm, BTMetric.dist_sq, add_comm]

end
end

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

open Score2

theorem map_hinge [CAT0 X] (c : ℝ) (f : Score2 L → X)
    (ord : Monotone f ∨ Antitone f)
    (norm : ∀ x, dist (f x) (f 0) = c * dist x 0)
    (lip : ∀ x y, dist (f x) (f y) ≤ c * dist x y)
    (x : Score2 L) :
    f x = interp (f ((x ⊓ 0).scale 2)) (f ((x ⊔ 0).scale 2)) (1/2) := by
  let a := dilate 2 (x ⊓ 0)
  let b := dilate 2 (x ⊔ 0)
  rw [← Score2.dilate_eq, ← Score2.dilate_eq]
  change f x = interp (f a) (f b) _
  have ha : a ≤ 0 := by
    intro t
    simp [a, Score2.dilate_eq, Score.ge_scale _ (by norm_num : (0:ℝ)<2), Score.zero_def,
      div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have hb : 0 ≤ b := by
    intro t
    simp [b, Score2.dilate_eq, Score.ge_scale _ (by norm_num : (0:ℝ)<2), Score.zero_def,
      div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have leap : dist (f a) (f 0) ^ 2 + dist (f 0) (f b) ^ 2 ≤ dist (f a) (f b) ^ 2 := by
    rcases ord with m|m
    · exact obtuse (m ha) (m hb)
    rw [add_comm, dist_comm, dist_comm (f a) (f 0), dist_comm (f a) (f b)]
    exact obtuse (m hb) (m ha)
  rw [norm, dist_comm (f 0) (f b), norm, dist_dilate_zero _ (by norm_num : (0:ℝ)≤2),
    dist_dilate_zero _ (by norm_num : (0:ℝ)≤2)] at leap
  have lower : 2 * (c * dist x 0) ≤ dist (f a) (f b) := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [mul_pow, mul_pow, ← two_halves]
    apply le_trans _ leap; exact le_of_eq (by ring)
  apply eq_interp (by norm_num) (by norm_num)
  · apply (lip _ _).trans
    rw [twice_low]; linarith
  · apply (lip _ _).trans
    rw [twice_high]; linarith

end Hinge
end OAI.NumberTheory.Langlands.BlochKato
