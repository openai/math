module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalTor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-!
# Reversal of evaluations (definitions)

A predicate for two evaluations being counterparts, and a chosen transport function.
Existence, homeomorphy and measure preservation use `EvalSimplex`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  (h : r.Reflects v w)

/-- Two evaluations match up (lengths agree via torsion reversal). -/
structure Matches (_ : r.Reflects v w) (e : v.Eval) (f : w.Eval) : Prop where
  len (X : R.C) [IsTorsion X] : f.len (r.tor X) = e.len X

/-- Matching evaluation (if one exists). -/
def eval (e : v.Eval) : w.Eval :=
  open Classical in
  if k : ∃ f, h.Matches e f then k.choose else Classical.ofNonempty

theorem matches_eval_of {e : v.Eval} (k : ∃ f, h.Matches e f) :
    h.Matches e (h.eval e) := by
  rw [eval, dite_eq_left k]
  exact k.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
