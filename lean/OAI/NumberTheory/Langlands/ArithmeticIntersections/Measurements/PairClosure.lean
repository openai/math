module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairProof
import OAI.NumberTheory.Langlands.ChainSubgaussian

/-! PairAPI holds. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

theorem pairAPI : PairAPI := by
  apply pair_proof
  intro μ hp h v w hx hy
  exact h.isGaussian_pair hp hx hy 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
