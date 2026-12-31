module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.EnvelopeProof

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

theorem envelopeAPI : EnvelopeAPI where
  score := Price.Raw.score_proof

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
