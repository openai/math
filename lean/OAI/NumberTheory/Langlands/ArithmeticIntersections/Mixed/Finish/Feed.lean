module

public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.OfferAPI.OfferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Assemble
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.WinAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI

/-!
# Bundled inputs for static construction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open Arith First

structure Feed : Prop where
  grouping : HaveGroupingKit
  canSpec : HaveCanSpec
  avg : Avg.HubAPI
  agg : Agg.API
  transfer : HubTransferAPI
  home : Base.HaveHome
  width : WidthTheory
  resonance : ResonanceTheory
  offer : OfferAPI
  limitSpec : LimitSpecAPI
  specWin : HaveSpecWin
  window : WindowAPI

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
