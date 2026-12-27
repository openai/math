module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

namespace OAI.NumberTheory.BirchSwinnertonDyer

/-- Arithmetic samples: extracted from the comparison via one Basin. -/
public theorem BSD.P6.SampleSpec.arithmetic : BSDSpec.Samples.ArithmeticSamples :=
  (BSD.P6.SampleSpec.comparison BSD.P4.Basin.chosen).arithmetic

end OAI.NumberTheory.BirchSwinnertonDyer
