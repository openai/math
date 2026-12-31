module

public import OAI.NumberTheory.Langlands.Base.TransportAPI
import OAI.NumberTheory.Langlands.Relay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.TransportClosure

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith

public theorem haveRelay : HaveRelay := by
  exact @haveRelay_of separationTransport OC.baseAPI OC.transport ExistsECAPI.proved
    LimitsAPI.proved PlaceBridgeAPI.proved

end OAI.NumberTheory.Langlands.Base
