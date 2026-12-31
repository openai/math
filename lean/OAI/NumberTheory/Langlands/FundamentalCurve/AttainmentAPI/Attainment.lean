module

public import OAI.NumberTheory.Langlands.RunAPI
public import OAI.NumberTheory.Langlands.ED.Closure

import OAI.NumberTheory.Langlands.FundamentalCurve.Reach.Engine
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ED.Standard
import OAI.NumberTheory.Langlands.ED.UnaryPencilClosure
import OAI.NumberTheory.Langlands.ED.StandardCode.CodeClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.RunAPI.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometry.GeometryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Integrality
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.KitTheory.BuildClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.StageFactory.FactoryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.StripeReturn.StripesClosure
import OAI.NumberTheory.Langlands.Base.BaseScalar
import OAI.NumberTheory.Langlands.FundamentalCurve.BoostAPI.Boost
import OAI.NumberTheory.Langlands.FundamentalCurve.AttainDescentAPI.AttainDescent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Closure
import OAI.NumberTheory.Langlands.ED.Concentration
import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.API.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Depot.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bank
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Factory.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleAPI.Closure

/-! Closure: AttainmentAPI using standard ED ensemble. -/

open OAI.NumberTheory.Langlands ArithmeticIntersections FundamentalCurve

attribute [local instance]
  RunAPI.proved
  HaveTapeTransfer.proved
  modesTheory
  exactWavesTheory
  SetupPricesAPI.proof
  Jet.SetupAPI.proved
  KernelAPI.proved
  OptimizationAPI.proved
  VolumeGeometry.proved
  MatrixVolume.integralityTheorem
  BaseDescentAPI.proved
  Var.KitTheory.proved
  Var.StageFactory.proved
  BoostAPI.proved
  AttainDescentAPI.proved
  Arith.clearSplitAPI
  Spec.frameAPI
  Spec.calibration
  ED.Concentration.proof
  Vistas.packetAPI
  FrameBridge.API.proved
  Arith.LimitsAPI.proved
  Down.Depot.proved
  Spindle.portAPI
  Mirror.bankAPI
  Mirror.Factory.proved
  Spindle.SpindleAPI.proved

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Langlands.ED.Standard

public theorem AttainmentAPI.standard : AttainmentAPI := by
  open Langlands.ED.StandardCode in
    exact Reach.reach (fun B _ => StripeReturn.of_ec B.exists_ec.choose_spec)
      (fun B _ => B.heightScalar_valid)
      Reach.engine

end OAI.NumberTheory.Langlands.FundamentalCurve
