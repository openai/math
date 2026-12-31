module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.VoyageClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.StrongMovesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Solve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Assembly
import OAI.NumberTheory.Langlands.LMS.SyncClosure
import OAI.NumberTheory.Langlands.LMS.Rel
import OAI.NumberTheory.Langlands.LMS.Close
import OAI.NumberTheory.Langlands.LMS.CloseTits
import OAI.NumberTheory.Langlands.LMS.TitsClosure
import OAI.NumberTheory.Langlands.LMS.JClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

attribute [local instance]
  voyageOverAPI strongMoves Arith.HullAPI.proved
  LMS.haveSync LMS.relTheory LMS.titsTheory LMS.jTheory makeAssembly


public theorem qAPI : QAPI := by
  exact solution

end OAI.NumberTheory.Langlands.ArithmeticIntersections
