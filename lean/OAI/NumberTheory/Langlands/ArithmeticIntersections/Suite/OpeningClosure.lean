module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Opening
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.OpeningProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.CarryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite

public theorem opening : Opening := by
  have := BX.theory
  have := Mixed.Finish.assemblyAPI
  have := Reel.ReturningAPI.proved
  have := Reel.paintAPI
  exact @opening_proof _ _ _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite
