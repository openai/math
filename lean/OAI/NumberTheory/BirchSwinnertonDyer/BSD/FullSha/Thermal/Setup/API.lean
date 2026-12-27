module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Finish

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup

/-- Thermal packing theorem. -/
public theorem packing (s : Setup) (h : s.Ready) : s.Collision := by
  exact packing_impl s h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup
