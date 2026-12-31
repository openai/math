module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Cross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CrossZip
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.Port.PortObserveClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

public theorem haveCross : HaveCross := @haveCross_aux LMS.jTheory Port.observe

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
