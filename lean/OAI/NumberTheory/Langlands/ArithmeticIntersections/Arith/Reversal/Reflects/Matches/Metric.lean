module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches.ReversalEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalSpecVisible

/-!
# Tangent and duration under arithmetic reversal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches

open Place

variable [TangentAPI] {R S : Arith} [R.IsDense] {r : Reversal R S}
  {v : R.Place} {w : S.Place} {h : r.Reflects v w} {e : v.Eval} {f : w.Eval}
  (m : h.Matches e f) (s : Specialization v) (t : Specialization w) [s.Good] [t.Good]
  (A : R.Bundle)
include m

theorem gap_sp_cut (a b : ℝ) (p q : A.Cut) :
    f.gap (t.sp a b (r.bundle A) (r.cut p)) (t.sp a b (r.bundle A) (r.cut q)) =
    e.gap (s.sp a b A q) (s.sp a b A p) := by
  have hs (x : A.Cut) := h.windowCut_sp_visible s t
    (neg_add_cancel b) (neg_add_cancel a) (A.visible_of_dense x)
  rw [← hs p, ← hs q, m.gap_windowCut, e.winGap_duration, e.winGap_duration]
  simp [width, sub_eq_add_neg, add_comm]

theorem winGap_cut (d : ℝ) (p q : A.Cut) :
    f.winGap t (r.bundle A) d (r.cut p) (r.cut q) = e.winGap s A d q p := by
  rw [Eval.winGap, Eval.winGap, m.gap_sp_cut s t]

theorem winDist_cut (d : ℝ) (p q : A.Cut) :
    f.winDist t (r.bundle A) d (r.cut p) (r.cut q) = e.winDist s A d p q := by
  simp only [Eval.winDist, m.winGap_cut s, add_comm]

theorem tanGap_cut (p q : A.Cut) :
    f.tanGap t (r.bundle A) (r.cut p) (r.cut q) = e.tanGap s A q p := by
  simp only [Eval.tanGap, m.winGap_cut s]

theorem tanDist_cut (p q : A.Cut) :
    f.tanDist t (r.bundle A) (r.cut p) (r.cut q) = e.tanDist s A p q := by
  simp only [Eval.tanDist, m.tanGap_cut s, add_comm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.Matches
