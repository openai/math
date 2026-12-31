module

public import OAI.NumberTheory.Langlands.Arch.Crude
import OAI.NumberTheory.Langlands.Arch.CrudeProof
import OAI.NumberTheory.Langlands.Arch.GrowthClosure
import OAI.NumberTheory.Langlands.Arch.BridgeClosure

/-!
# Crude Whittaker decay (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.Arch

theorem crudeWh : CrudeWh := @crudeWh_of_bridge moderateGrowth whBridge

end OAI.NumberTheory.Langlands.Arch
