module

public import OAI.NumberTheory.Langlands.LMS.CompletionAPI
public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.MixedMaxAPI
public import OAI.NumberTheory.Langlands.LMS.SyncAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.API
public import OAI.NumberTheory.Langlands.OC.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SymBridgeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssaySupply
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.BuildAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostCompare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.RawPG.RawPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.API

/-!
# Shared inputs to FieldMeso and loans
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

/-- Large collection of upstream interfaces shared between field mesoscopes
and loan closures. -/
structure Spine : Prop where
  supply : AssaySupply
  costs : CostAPI
  comparison : CostComparisonAPI
  vol : VolAPI
  geo : RawPG
  sym : SymAPI
  bridge : SymBridgeAPI
  seeds : SeedAPI
  flags : FlagAPI
  route : RouteAPI
  schedule : ScheduleAPI
  decoration : DecorKit
  oc : OC.FromInput
  lin : Linearize.LinearizeAPI
  completion : LMS.CompletionTheory.{0}
  tits : LMS.TitsTheory.{0}
  hull : LMS.HullTheory.{0}
  sync : LMS.HaveSync.{0}
  mixedMax : LMS.HaveMixedMax.{0,0}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
