module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalTensorMin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle

/-!
# Local evaluations preserve specialization ranks

We use a variant of the variance proof of amb:evaluations: for the tensor square
we look at the meet ("rectangle") in the same width. At an evaluation this has
length the integral of the min over pairs of independent displacements in [0,h].
Since h min(s,t) ≥ st, this controls the second moment of evaluated length, and
the rectangle specialization identity allows computing its average, giving
variance zero. No density/completeness assumptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

open _root_.MeasureTheory

private theorem variance {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {f g : Ω → ℝ} {a : ℝ} (c : Continuous f)
    (if' : Integrable f μ) (ig : Integrable g μ)
    (mf : ∫ x, f x ∂μ = a) (mg : ∫ x, g x ∂μ = a * a)
    (ineq : ∀ x, f x * f x ≤ g x) (x) : f x = a := by
  let r y := (g y - 2 * a * f y) + a * a
  have bound y : (f y - a) ^ 2 ≤ r y := by
    unfold r
    linear_combination ineq y
  have ig' : Integrable (fun y => g y - 2 * a * f y) μ := ig.sub (if'.const_mul _)
  have z : ∫ y, r y ∂μ = 0 := by
    unfold r
    rw [integral_add ig' (integrable_const _),
      integral_sub ig (if'.const_mul _), integral_const_mul, mf, mg]
    simp; ring
  have ir : Integrable r μ := ig'.add (integrable_const _)
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun y => (sq_nonneg _).trans (bound y)) ir).mp z
  refine congrFun ((c.ae_eq_iff_eq μ continuous_const).mp (ae.mono ?_)) x
  intro y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((bound y).trans_eq hy |>.antisymm (sq_nonneg _)))

open Place

private theorem strip [EvalSimplex] {v : R.Place} (e : v.Eval)
    (s : Specialization v) [s.Good] {h : ℝ} (hh : 0 ≤ h) (A : R.Bundle) (X : A.Cut) :
    e.value (s.strip 0 h A X) = h * R.rank X.obj := by
  have hw : width 0 h = h := by simp [width, hh]
  let y := s.strip 0 h A X
  let z := s.strip 0 h (A.tensor A) (X.tensor X)
  refine variance v.law (Eval.continuous_value y)
    (integrable_value y) ((integrable_value z).mul_const h) ?_ ?_ ?_ e
  · rw [integral_value, s.rank_strip, min_eq_left hh, hw, mul_zero, zero_add]
  · have hr : R.rank (X.tensor X).obj = R.rank X.obj * R.rank X.obj := X.len_sb_tensor X
    rw [integral_mul_const, integral_value, s.rank_strip, min_eq_left hh, hw, hr]
    ring
  · intro f
    have l := s.strip_nonneg hh A X
    have u := s.strip_upper 0 h A X
    have b := f.mul_le_tensor_inf_value 0 _ 0 _ l u l u
    rwa [s.zero_tensor_strip, s.strip_tensor_zero, inf_comm, ← s.strip_rect,
      Lat.zero_tensor_zero, f.value_zero, f.value_zero, sub_zero, sub_zero] at b
theorem EvalRank.of_simplex [EvalSimplex] : EvalRank where
  len_sp' {R v} e s _ a b A X := by
    have k : e.value (s.strip a b A X) = A.rank * min a b + e.len (s.sp a b A X).obj :=
      e.value_grow ..
    rcases le_total a b with h | h
    · have t := e.value_shift (s.strip 0 (b - a) A X) a
      rw [s.shift_strip, zero_add, sub_add_cancel, k, min_eq_left h,
        strip e s (sub_nonneg.mpr h)] at t
      rw [width, max_eq_left (sub_nonneg.mpr h)]
      linear_combination t
    · rw [s.strip_of_ge a b A X h, e.value_scalar, min_eq_right h] at k
      rw [width, max_eq_right (sub_nonpos.mpr h), zero_mul]
      exact (left_eq_add.mp k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
