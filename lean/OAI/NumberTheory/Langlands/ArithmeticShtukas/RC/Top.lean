module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalAPI.Horizontal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.WireOp
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.Seed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Sat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Rank
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Closure
import OAI.NumberTheory.Langlands.OpExternal
import OAI.NumberTheory.Langlands.OpWire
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
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.NeedleProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI.GammaClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] {L : T.Lock}

section

open Tower Arith

attribute [local instance]
  HorizontalCornerAPI.proved
  LimitsAPI.proved Arith.DiagonalAPI.proved Base.HaveRefuge.of_limits
  Base.HaveRefuge.home haveSC
  InsertionAPI.proved DiagonalInsertionAPI.proved ActiveAPI.proved HaveDiagActual.proved
  HasWireRealizations.proved HasWireExtensions.proved Transverse.BaseStrongAPI.proved
  TowerCompletionAPI.proved LevelCoverAPI.proved
  KernelAPI.proved RectanglesAPI.proved HaveTapeSource.proved
  PlaceBridgeAPI.proved HaveTiltTrick.proved
  LevelSourceAPI.proved HaveRestoration.proved HaveAtlas.proved
  GammaAPI.proved JetLevelAPI.proved HaveContact.proved

private theorem lock_hc_proof
    (m : L.unary.Model) : m.wire.HC := by
  refine Shut.hc
    (fun _ _ r _ d => Base.Relay.preserves r d)
    (fun _ _ => by infer_instance)
    SlopeTensor.proved ?_ m
  intro _ J _ i y e _ d _ hi
  exact d.lock_fresh_of_halo L Halo.proved hi

end

public theorem lock_hc (m : L.unary.Model) : m.wire.HC := by
  exact lock_hc_proof m

public theorem lock_hc_op (m : L.unary.op.Model) : m.wire.HC := by
  -- Compare `Retrolaw.hc`.
  let : Abel B.R.N.op.op := inferInstanceAs (Abel B.R.N)
  exact TFun.HC.of_retro (lock_hc m.retro)

public theorem lock_rank (m : L.unary.Model) :
    QLinear B.R.N ∧ AllLengths B.R.N ∧ QLinear m.cat ∧ AllLengths m.cat ∧
      m.wire.Scales 1 := by
  have := HaveAtlas.proved
  have : HasWireExtensions.{0} := HasWireExtensions.proved
  exact Shut.rank m

public theorem lock_rank_op (m : L.unary.op.Model) :
    QLinear B.R.N.op ∧ AllLengths B.R.N.op ∧ QLinear m.cat ∧ AllLengths m.cat ∧
      m.wire.Scales 1 := by
  have := HaveAtlas.proved
  have : HasWireExtensions.{0} := HasWireExtensions.proved
  exact Shut.rank_op m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
