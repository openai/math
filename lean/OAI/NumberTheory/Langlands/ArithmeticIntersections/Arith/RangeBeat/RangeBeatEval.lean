module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RangeBeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality

/-! Depth controls before passing to compact points. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RangeBeat

variable {R S : Arith} {m : Map R S} {v : S.Place} {a b : ℝ}
  {A B : R.Bundle} {f : Mor A.obj B.obj} [TraceKit S]

theorem trace (h : RangeBeat m v a b A B f) (ha : 0 < a) (e : v.Eval) :
    e.trace (m.c B.obj) a = e.trace (m.c f.range.quot) a := by
  simpa only [e.trace_reduce, zero_sub, neg_neg, min_self] using
    e.trace_iso (h.lower ha).iso a

theorem done (h : RangeBeat m v a b A B f) (e : v.Eval) :
    e.Done (m.c f.range.quot) b := by
  rw [Place.Eval.Done, e.loss_eq_len h.killed.isLocal, e.trace_eq_len h.killed]

theorem away (h : RangeBeat m v a b A B f) {w : S.Place}
    (c : v.Coprime w) (e : w.Eval) :
    e.Done (m.c f.range.quot) 0 := by
  refine iSup_le fun t => ENNReal.ofReal_le_ofReal ?_
  have z (a) := c.reduce h.killed.isLocal (-a) 0
  rcases le_total 0 t with ht|ht
  · have u := e.trace_iso ((z t).iso (z 0)) t
    rw [e.trace_reduce, e.trace_reduce, zero_sub, neg_neg, min_self,
        neg_zero, sub_zero, min_eq_right ht] at u
    exact u.le
  · exact e.trace_mono _ ht
