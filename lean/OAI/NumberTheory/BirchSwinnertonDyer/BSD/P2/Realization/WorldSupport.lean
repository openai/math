module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem probeSupport (R : Realization) [R.World] : R.ProbeSupport := by
  exact R.world_heavy.supports

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
