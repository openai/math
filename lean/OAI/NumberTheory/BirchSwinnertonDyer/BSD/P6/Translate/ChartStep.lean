module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples.ChartStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Charts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.ChartStepImpl

/-! # Displacement for lengths (`ChartStep`) -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate

open P4 Spec BSDSpec

public theorem chartStep (B : Basin) :
    Samples.ChartStep (machine B) (WaterProof.currents B.toContext) := by
  exact chartStep_impl B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
