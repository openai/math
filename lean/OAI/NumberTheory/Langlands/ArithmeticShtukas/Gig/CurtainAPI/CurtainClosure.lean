module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Curtain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.CurtainCall
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.DeleteClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMask.Mask
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryTape.UnaryTape
import OAI.NumberTheory.Langlands.FundamentalCurve.SectionGeneration.SectionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelStableAPI.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas

/-! Closure for CurtainAPI. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open FundamentalCurve

attribute [local instance]
  Rack.natTransferWorks
  Rack.deleteAPI
  HaveMask.proved
  LevelSourceAPI.proved
  HaveUnaryTape.proved
  SectionGeneration.proved
  LevelStableAPI.proved
  HaveAtlas.proved

public theorem CurtainAPI.proved : CurtainAPI := by
  exact curtainAPI

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
