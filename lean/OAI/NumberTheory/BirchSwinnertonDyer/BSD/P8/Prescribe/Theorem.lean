module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Prescribe.Prescribe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe.Compare

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe

public theorem prescribe : BSDSpec.Prescribe.Theorem := by
  exact prescribe_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Prescribe
