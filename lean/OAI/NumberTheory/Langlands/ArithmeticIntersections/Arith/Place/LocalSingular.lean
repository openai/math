module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalEvalLength
public import OAI.NumberTheory.Langlands.BF.Singular

/-!
# Singular numbers at one place

See P1 measurements:D:singular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open MeasureTheory

variable {R : Arith} (v : Place R) [v.Central] {X Y : v.L}

def singLaw (e : v.Eval) (f : Mor X Y) : Measure ℝ :=
  BF.singLaw e.length (v.bounded.map f)

instance (e : v.Eval) (f : Mor X Y) : IsFiniteMeasure (v.singLaw e f) := by
  unfold singLaw
  infer_instance

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
