module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSource.ComponentFrameSource
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameLace
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.PalaceProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Framed
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Phase
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI.HighClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.KeeperAPI.KeeperClosure
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SimultaneousClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.Base.Ballot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClosureBasic

import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PitchLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePin.Pin
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts

/-! Frame source theorem closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Arith

attribute [local instance]
  LevelCoverAPI.proved Jet.MotionAPI.proved Jet.SetupAPI.proved
  JetLaw.HighAPI.proved Qualify.KeeperAPI.proved
  PNT.primeTheorem GermExactAPI.proved CoreAPI.proved HaveTapeTransfer.proved
  TangentAPI.proved EvalSimplex.proved EvalRank.proved
  HaveTiltTrick.proved HaveCanSpec.proved haveGroupingKit Base.VoteAPI.proved
  HaveMixed.proved HavePin.proved HaveRestoration.proved HaveSpectrum.proved

public theorem FrameSource.proved : FrameSource := by
  have : FrameRealize := frameRealize Jet.PhaseTheorem.proved
  have : PalaceAPI := palaceAPI (fun q => Tower.pitchLaw _ q)
  exact frameSource Toric.toric

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
