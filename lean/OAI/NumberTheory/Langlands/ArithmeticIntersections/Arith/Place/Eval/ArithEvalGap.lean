module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-! Local gaps at evaluations. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} (e : v.Eval) {X : R.C}

/-- Directed distance in evaluated length (used on local objects). -/
def gap (U V : Sb X) : ℝ :=
  e.len U.obj - e.len (U ⊓ V).obj

/-- Distance in evaluated length (used on local objects). -/
def dx (U V : Sb X) : ℝ := e.gap U V + e.gap V U

theorem continuous_gap (v : Place R) (U V : Sb X) :
    Continuous (fun e : v.Eval => e.gap U V) :=
  (continuous_len ..).sub (continuous_len ..)

theorem continuous_dx (v : Place R) (U V : Sb X) :
    Continuous (fun e : v.Eval => e.dx U V) :=
  (continuous_gap ..).add (continuous_gap ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
