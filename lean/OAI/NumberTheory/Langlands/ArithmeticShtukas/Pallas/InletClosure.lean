module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Inlet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.InletProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.RankQuotClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open FundamentalCurve

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Pallas g) [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K]

public theorem inlet : W.Inlet := by
  have := HaveDiagActual.proved
  have := SecantAPI.proved
  exact W.inlet_of_api

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
