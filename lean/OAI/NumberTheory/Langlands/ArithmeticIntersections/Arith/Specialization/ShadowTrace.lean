module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowShadow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Trace of the quotient by a strip
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]

open Place

/-- Quotient by a specialized cut via the shadow quotient, all shorter widths. -/
def spQuotIso {a b d : ℝ} (h : width a b ≤ d) (A : R.Bundle) (X : A.Cut) :
    IsoA (s.sp a b A X).quot (v.reduce a b (A.shadow (s.strip (-d) 0 A X).form).quot) := by
  rw [← s.reduce_shadow_strip h]
  exact ((v.reduce_rightExact ..).quotComp_isIso _).iso

variable (e : v.Eval) [EvalRank]

theorem eval_len_sp_quot (a b : ℝ) (A : R.Bundle) (X : A.Cut) :
    e.len (s.sp a b A X).quot = width a b * (A.rank - R.rank X.obj) := by
  have g := e.len_exact (v.isLocal_reduce a b A.obj) (s.sp a b A X).short
  rw [Place.Eval.len_reduce, e.len_sp, ← A.rank_eq_rk] at g
  rw [mul_sub, g, add_sub_cancel_left]

variable [TraceKit R]

theorem trace_shadow_quot {d t : ℝ} (ht : t ≤ d) (A : R.Bundle) (X : A.Cut) :
    e.trace (A.shadow (s.strip (-d) 0 A X).form).quot t =
      max t 0 * (A.rank - R.rank X.obj) := by
  rcases le_total t 0 with h | h
  · rw [TraceKit.trace_of_nonpos _ _ h, max_eq_right h, zero_mul]
  have w : width 0 t = t := by rw [width, sub_zero, max_eq_left h]
  have g := TraceKit.trace_iso e (s.spQuotIso (w.trans_le ht) A X) (width 0 t)
  rw [TraceKit.trace_reduce,
    TraceKit.trace_eq_len e ((v.killed_reduce 0 t A.obj).of_epic (s.sp 0 t A X).proj_epic),
    s.eval_len_sp_quot, w, sub_zero, min_self] at g
  rw [← g, max_eq_left h]

theorem trace_sp_quot (a b t : ℝ) (A : R.Bundle) (X : A.Cut) :
    e.trace (s.sp a b A X).quot t =
      min (max t 0) (width a b) * (A.rank - R.rank X.obj) := by
  have h : min t (b - a) ≤ width a b := (min_le_right ..).trans (le_max_left ..)
  rw [TraceKit.trace_iso e (s.spQuotIso le_rfl A X), TraceKit.trace_reduce,
    s.trace_shadow_quot e h, width, max_min_distrib_right]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
