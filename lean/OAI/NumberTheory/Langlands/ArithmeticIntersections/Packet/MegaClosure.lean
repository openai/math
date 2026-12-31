module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Refinable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Factory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.InterpolationClosure

/-! # Mega and refinable theories -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

public theorem refinableTheory : RefinableTheory := by
  exact @refinableTheory_of outcomeAPI _ satTheory Port.observe Mega.Build.theory

public theorem megaTheory : MegaTheory := by
  exact @RefinableTheory.megaTheory refinableTheory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
