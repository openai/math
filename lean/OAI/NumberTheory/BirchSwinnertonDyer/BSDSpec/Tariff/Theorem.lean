module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Correction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Smooth.Pass


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

open BSD.Tariff

public theorem theoremGoal : Goal :=
  ⟨Smooth.oneCount.good, Trace.canonical, scene Smooth.picStep Smooth.traceStep, price⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff
