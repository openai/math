module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Comparison

/-!
# Comparison theorem interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- Arithmetic comparison with neutral laws. -/
class CompassAPI : Prop where
  comparison (R : Arith) [Ready R] : R.Comparison
  escaped {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith}
      [∀ i, Ready (R i)] [Rich T]
      {s : Map T L} (_ : ALim U R s) :
    (T.nGenT.seq s.gT).External

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
