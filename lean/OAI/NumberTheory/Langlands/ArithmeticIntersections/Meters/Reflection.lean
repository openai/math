module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console
public import OAI.NumberTheory.Langlands.LMS.GaussMix

/-!
# Specialization reflects powered distances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter Arith MeasureTheory
open scoped _root_.Topology

variable [HaveSun] {R : Arith} [Full R]

/-- Specialization reflects distances by recession on neutral rows and
preserves displacement from the origin, including in evaluations. -/
structure Reflects (v : R.Place) : Prop where
  recedes {A : Row R.B} (neutral : A.bdl.Neutral) (x y : R.generic A) :
    Tendsto (fun t : ℝ =>
      dist (v.canSun (dilate t x)) (v.canSun (dilate t y)) / t)
      atTop (𝓝 (dist x y))
  disp {A : Row R.B} (neutral : A.bdl.Neutral) (x : R.generic A) (e : v.Eval) :
    displacement 0 (v.sections.rep (v.canSun x) e) = displacement 0 x

variable {v : R.Place} {A : Row R.B}

omit [R.Full] in
lemma square_at_eval (x y : v.system A) {m : ℝ}
    (h : ∀ e : v.Eval, dist (v.sections.rep x e) (v.sections.rep y e)^2 = m) :
    dist x y ^ 2 = m := by
  rw [← v.sections.integral_dist_sq]
  simp [h]

omit [R.Full] in
lemma eq_at_eval {x y : v.system A}
    (h : ∀ e : v.Eval, v.sections.rep x e = v.sections.rep y e) :
    x = y := by
  have k : dist x y ^ 2 = 0 :=
    square_at_eval x y (fun e => by rw [h, dist_self]; norm_num)
  simpa using k

namespace Reflects

lemma square (r : Reflects v) (neutral : A.bdl.Neutral)
    (x y : R.generic A) {m : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t →
      dist (v.canSun (dilate t x)) (v.canSun (dilate t y)) ^ 2 = t^2 * m) :
    dist x y ^ 2 = m := by

  apply tendsto_nhds_unique ((r.recedes neutral x y).pow 2)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [div_pow, h t ht.le]
  field_simp

lemma reflect (r : Reflects v) (neutral : A.bdl.Neutral)
    {x y : R.generic A}
    (h : ∀ t : ℝ, 0 ≤ t → v.canSun (dilate t x) = v.canSun (dilate t y)) :
    x = y := by
  have k : dist x y ^ 2 = 0 :=
    r.square neutral x y (fun t ht => by rw [h t ht]; simp)
  simpa using k

end Reflects
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
