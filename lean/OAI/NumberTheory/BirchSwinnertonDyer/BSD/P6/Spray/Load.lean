module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Reader
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens.Assembly

/-! Existence of comparison maps satisfying the `Readout` interface. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

public theorem exists_readout : Nonempty Readout := by
  exact Lens.assembly

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
