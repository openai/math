module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Uniform
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assembly
import OAI.NumberTheory.Langlands.Separation.NormalProof
import OAI.Probability.Langlands.WeightedSep.Results
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.OC.PersistentClosure
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.OC.WireClosure

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Probability.Langlands

public theorem uniformAPI : UniformAPI := by
  have _ := OC.wireAPI
  have _ := WeightedSep.results.{0}
  exact uniformAPI_of Separation.normalAPI

public theorem assemblyAPI : AssemblyAPI := by
  have _ := OC.wireAPI
  have _ := WeightedSep.results.{0}
  have _ := Arith.separationTransport
  have _ := OC.persistent
  have _ := OC.baseAPI
  have _ := Arith.HaveTiltTrick.proved
  have _ := Arith.LimitsAPI.proved
  have _ := Arith.ExistsECAPI.proved
  exact assemblyAPI_of Separation.normalAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
