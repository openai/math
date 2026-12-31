module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Geometry
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.GeometrySat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.Base.Refuge
import OAI.NumberTheory.Langlands.Base.Returning
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectanglesAPI.RectanglesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve

attribute [local instance]
  Arith.LimitsAPI.proved Arith.DiagonalAPI.proved Base.HaveRefuge.of_limits
  Base.HaveRefuge.home haveSC
  InsertionAPI.proved DiagonalInsertionAPI.proved ActiveAPI.proved
  HaveDiagActual.proved FreshCollisionAPI.proved
  HasWireExtensions.proved Transverse.BaseStrongAPI.proved
  TowerCompletionAPI.proved LevelCoverAPI.proved
  KernelAPI.proved RectanglesAPI.proved HaveTapeSource.proved
  Arith.PlaceBridgeAPI.proved Arith.HaveTiltTrick.proved

public theorem GeometryAPI.proved : GeometryAPI := by
  exact geometryAPI
    (fun _ _ r _ d => Base.Relay.preserves r d)
    (fun _ _ => by infer_instance)
    Arith.SlopeTensor.proved

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
