module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Uniform

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

/-- Four-term quotient comparison, before using a calibrated curve. -/
theorem pairLaw : PairLaw := by
  exact (relativeSamples P4.Basin.chosen).law

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
