module

public import OAI.NumberTheory.Langlands.Base.Wealth
import OAI.NumberTheory.Langlands.WealthProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssemblyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.TransportClosure
import OAI.NumberTheory.Langlands.Ribbon.Closure

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

public theorem haveWealth : HaveWealth := by
  have _ := Arith.separationTransport
  have _ := OC.transport
  have _ := OC.baseAPI
  have _ := Arith.HaveTiltTrick.proved
  have _ := Ribbon.api
  have _ := Arith.ExistsECAPI.proved
  exact haveWealth_of Sep.uniformAPI

end OAI.NumberTheory.Langlands.Base
