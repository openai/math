module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.RelayRuns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.RelayProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.ScaleProof

/-! # Persistence both through relay and scale -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence

theorem proof [Season] [Digit.ShellAPI] [Arith.EvalSimplex] : Theory where
  relay := relay
  scale c _ _ P h := Portable.scale c P h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
