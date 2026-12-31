module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Results
import OAI.NumberTheory.Langlands.Separation.NormalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.UniformSeed.OfScalarSeed

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem ProvisionAPI.proved : ProvisionAPI := by
  have := ScalarSeed.results.{0}
  obtain ⟨B,h⟩ := (ScalarSeed.Results.seed Separation.normalAPI.{0}.1).seedBounded
  refine ⟨B,?_⟩
  intro R _
  obtain ⟨D,hD⟩ := Rich.sep (R := R)
  have := hD.complete
  exact h R.N hD.separating

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
