module

public import OAI.NumberTheory.Langlands.BlochKato.TP.TapeAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.TapeAPI.Finish
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelPersistenceAPI.SinglePersistenceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelPostAPI.Post
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArtinLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.StandaloneAPI.StandaloneClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceContactClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.IDClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.BlochKato.TP.AlarmClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.MarkerTorque.MarkerClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.ForgeBeacon

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections FundamentalCurve Tower

attribute [local instance]
  Arith.HaveCanSpec.proved Arith.HaveTiltTrick.proved
  TowerCompletionAPI.proved LevelPersistenceAPI.proved LevelSourceAPI.proved
  LevelPostAPI.proved ActiveAPI.proved SetupPricesAPI.proof
  modesTheory KernelAPI.proved HaveTapeTransfer.proved TapeMap.PhaseAPI.proved
  PenaltyAPI.proved StandaloneAPI.proved DiagonalAPI.proved DeepDiagonalAPI.proved
  edgeGeometryDone

public theorem TapeAPI.proved : TapeAPI := by
  have : SendAPI := @sendAPI _ _ _ _ _ (fun _ _ ↦ inferInstance)
    fun B _ ↦ B.valid_P
  have : MasterAPI := { ambient := fun _ _ ↦ inferInstance }
  have : StampAPI := {}
  exact TapeAPI.finish (fun T ↦ T.exists_diagonal true)
    alarmAPI @MarkerTorque.proved ForgeBeacon.proved

end OAI.NumberTheory.Langlands.BlochKato.TP
