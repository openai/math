module

public import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Four-point comparison

The CAT(0) inequality implies the quadrilateral (Cauchy–Schwarz)
inequality by applying comparison twice and studying a quadratic
(cf. Paper 7 prices-flag-calculus). The same argument recovers
triangle inequality in constructions.
-/

public section

namespace OAI.NumberTheory.Langlands

lemma CAT0.quadratic_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 ≤ (1 - t) ^ 2 * a ^ 2 + t ^ 2 * b ^ 2 - t * (1 - t) * c) :
    c ≤ 2 * a * b := by
  rcases le_total c 0 with hc | hc
  · exact hc.trans (by positivity)
  have hdisc : discrim (a ^ 2 + b ^ 2 + c) (-2 * a ^ 2 - c) (a ^ 2) ≤ 0 := by
    apply discrim_le_zero
    intro t
    suffices h' : 0 ≤ (1 - t) ^ 2 * a ^ 2 + t ^ 2 * b ^ 2 - t * (1 - t) * c by
      linear_combination h'
    rcases le_total 0 t with ht | ht
    · rcases le_total t 1 with ht' | ht'
      · exact h _ ht ht'
      · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr ht')) hc).trans (by positivity))
    · exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr (ht.trans zero_le_one))) hc).trans
          (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  unfold discrim at hdisc
  linear_combination hdisc

/-- Triangle from comparison; useful in constructing metrics. Here
`a` and `b` are the legs and `c` the side to be bounded. -/
lemma CAT0.triangle_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 ≤ (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * c ^ 2) :
    c ≤ a + b := by
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  suffices hc : c ^ 2 - a ^ 2 - b ^ 2 ≤ 2 * a * b by linear_combination hc
  apply quadratic_bound ha hb
  intro t ht ht'
  linear_combination h t ht ht'

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X]

/-- Reshetnyak quadrilateral inequality. -/
lemma CAT0.quadrilateral (x y z w : X) :
    dist x w ^ 2 + dist y z ^ 2 - dist x z ^ 2 - dist y w ^ 2 ≤
      2 * dist x y * dist z w := by
  apply quadratic_bound dist_nonneg dist_nonneg
  intro t ht ht'
  have h := (sq_nonneg _).trans (dist_interp_interp_sq_le x w y z ht ht' ht ht')
  rw [dist_comm w y, dist_comm w z] at h
  linear_combination h

lemma CAT0.abs_quadrilateral (x y z w : X) :
    |dist x w ^ 2 + dist y z ^ 2 - dist x z ^ 2 - dist y w ^ 2| ≤
      2 * dist x y * dist z w := by
  refine abs_le.mpr ⟨?_, quadrilateral ..⟩
  rw [dist_comm z w]
  linear_combination quadrilateral x y w z

/-- Sum of squared diagonals ≤ sum of squared sides. -/
lemma CAT0.squared_diagonals (x y z w : X) :
    dist x z ^ 2 + dist y w ^ 2 ≤
      dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 + dist w x ^ 2 := by
  rw [dist_comm z w, dist_comm w x]
  linear_combination quadrilateral x y w z + sq_nonneg (dist x y - dist w z)

/-- Joint convexity of squared distance, with correction. -/
lemma dist_interp_interp_sq_le' (x y x' y' : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist (interp x y t) (interp x' y' t) ^ 2 ≤
      (1 - t) * dist x x' ^ 2 + t * dist y y' ^ 2 -
      t * (1 - t) * (dist x y - dist x' y') ^ 2 := by
  have ht'' := sub_nonneg.mpr ht'
  linear_combination dist_interp_interp_sq_le x y x' y' ht ht' ht ht'
    + t * (1 - t) * CAT0.quadrilateral x y x' y'

end OAI.NumberTheory.Langlands
