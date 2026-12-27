module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Auto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Transfer

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

public theorem goal : Goal canonical := by
  exact goal_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto
