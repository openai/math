module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakDLO
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DLOAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Extending weak energy from real epochs to arbitrary order
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem weakDLOVia [WeakEnergy] : WeakDLO := by
  have := stabilization
  exact weakDLO_aux

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
