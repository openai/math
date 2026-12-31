module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.WrapProof
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansMetricClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansCompatibleClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PersistenceClosure

/-! Closure for `WrapAPI`. -/

@[expose] public section

open OAI.NumberTheory.Langlands ArithmeticIntersections.Arith

theorem OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.wrapAPI : Elim.WrapAPI := by
  exact @Elim.wrap_of HasWireRealizations.proved envelopeAPI SpansMetricAPI.proved
    spansCompatibleAPI FormCompletionAPI.proved
