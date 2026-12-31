module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Intermediate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Realize
import OAI.NumberTheory.Langlands.WireRealizationClosure

/-!
# Realize closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open Rich Arith

theorem midpoint {R : Arith} [R.NeutralTensor] (S : Collection R) :
    Nonempty (Midpoint S) := by
  let := HasWireRealizations.proved.{0}
  let := HasWireExtensions.proved.{0}
  exact realize S

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
