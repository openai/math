module

public import OAI.NumberTheory.Langlands.ArtinWitness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ArtinPhase

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

public theorem artinAPI : ArtinAPI := by
  let := Arith.haveGroupingKit
  let := haveHorizonFrob
  exact artinAPI_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
