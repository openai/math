module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Theorem.PortableStatement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Copy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Loss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Ordinary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.PortableProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Engine.EngineClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitRetAPI.LimitRetClosure
import OAI.NumberTheory.Langlands.OC.BaseClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

attribute [local instance] PlaceBridgeAPI.proved

/-- P1 calculus:portable. -/
theorem theorem_portable : Theorem := by
  have := Engine.proved
  have := DiagonalAPI.proved
  have := FormCompleteAPI.proved
  have := LimitRetAPI.proved
  exact portable

/-- Ordinary coordinates supply the hypotheses of `theorem_portable`. -/
theorem ordinary {B : Base} (h : B.Ordinary) :
    Sizes B.R ∧ Escapes (designated B) := by
  have := OC.baseAPI
  exact ordinary' h

theorem place_copy {R S : Arith} {I : Type} {U : UFrame I}
    (p : Passage U (fun _ => R) S) (v : R.Place) :
    ∃! w, Nonempty (PlaceBridge p (fun _ => v) w) := by
  exact exists_unique_copy p v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
