module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Corollaries
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-! Place from a ray of ideals (generalizing `IdealRay`). -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac ENNReal

variable {R : Arith}

lemma Ideal.place [LinesInvertible R] (I : ℝ → R.Ideal) {m : ℝ} (hm : 0 < m)
    (zero : I 0 = 1) (mass : ∀ a, 0 ≤ a → (I a).mass = a * m)
    (mul : ∀ a b, 0 ≤ a → 0 ≤ b → I (a+b) = I a * I b) :
    ∃ v : R.Place, v.weight = m ∧
      ∀ s : ℝ, 0 ≤ s → v.path (-s) = (I s).form := by
  have inv (J : R.Ideal) : ∃ D : R.Twist, D.form = J.form := by
    refine LinesInvertible.twist _ ?_
    rw [← Ideal.form_one, Ideal.isometry.edist_eq, Ideal.edist_of_le J.le_one]
    exact ENNReal.ofReal_lt_top
  choose D hD using inv
  let d (x : ℝ) := D (I x)
  have z : d 0 = 0 :=
    Twist.ext (by simp [d, hD, zero, Ideal.form_one])
  have p (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : d (a+b) = d a + d b := by
    refine Twist.ext ?_
    simp only [d, hD, Twist.form_add, mul _ _ ha hb, Ideal.form_mul]
  have e (a : ℝ) (ha : 0 ≤ a) : (d a).deg = -(a * m) := by
    rw [Twist.deg, show (d a).form = _ from hD _, ← neg_neg (Form.deg _),
      ← Ideal.mass_eq, mass a ha]
  let w (x : ℝ) := d (max (-x) 0) - d (max x 0)
  have a (x : ℝ) : max (-x) 0 - max x 0 = -x := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_sub]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), sub_zero]
  have add (x y) : w (x+y) = w x + w y := by
    unfold w
    rw [sub_add_sub_comm, sub_eq_sub_iff_add_eq_add, ← p, ← p, ← p, ← p]
    · congr 1; linarith [a (x+y), a x, a y]
    all_goals positivity
  have n (s : ℝ) (hs : 0 ≤ s) : w (-s) = d s := by
    unfold w; rw [neg_neg, max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), z, sub_zero]
  refine ⟨⟨fun x => (w x).form, m, hm, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro x y h
    change w x ≤ w y
    rw [show x = -(y-x)+y by ring, add, n _ (sub_nonneg.mpr h), add_le_iff_nonpos_left]
    change (d _).form ≤ 0
    rw [show (d _).form = _ from hD _]
    exact (I _).le_unit
  · simp [w]; rfl
  · intro x y
    rw [add]; rfl
  · intro x
    change (w x).deg = _
    unfold w; rw [Twist.deg_sub, e _ (le_max_right ..), e _ (le_max_right ..)]
    linear_combination -m * a x
  · intro s hs
    change (w _).form = _
    rw [n _ hs]
    exact hD _


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
