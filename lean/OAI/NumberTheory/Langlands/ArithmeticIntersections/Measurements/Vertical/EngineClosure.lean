module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Theorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ScalarClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.PadClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.PlusClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.ProcessClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Closure
import OAI.NumberTheory.Langlands.Bose.NuClosure
import OAI.NumberTheory.Langlands.Bose.ScalarClosure
import OAI.NumberTheory.Langlands.Tensor.ScoresClosure

/-!
Closure of vertical raw valuation engine.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

public theorem engine : Engine := by
  let := Literal.helpers
  let := Literal.dagTheorem
  let := Oscillator.process
  let := Tensor.scoreAPI
  let := Bose.nuAPI
  let := Bose.slabAPI
  let := Bose.scalarAPI
  let := gateAPI
  let := stripAPI
  let := incrementAPI
  let : Parts := {
    helpers := inferInstance
    proc := inferInstance
    nu := inferInstance
    gate := inferInstance
    deck := deckAPI
    strip := inferInstance
    increment := inferInstance
    pad := padLaw }
  let := Assembly.theorem_assembly
  exact build_engine rawPlusLaw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
