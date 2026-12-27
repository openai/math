module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.ComparisonImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
open P4 Spec

public theorem comparison (B : Basin) :
    BSDSpec.Samples.Comparison (machine B) pantry compass := by
  exact comparison_impl B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec
