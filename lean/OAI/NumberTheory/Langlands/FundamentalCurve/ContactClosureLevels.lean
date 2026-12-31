module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactProofLevels
import OAI.NumberTheory.Langlands.FundamentalCurve.Legwork
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.BandAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidPrepClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindow.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers.Stabilizers
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CylClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure

/-! Closure: level contacts. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem Contact.Legwork.proved : Contact.Legwork := by
  open Arith in
  exact @Contact.legwork HaveCanSpec.proved HaveTiltTrick.proved
    LevelSourceAPI.proved JetLevelAPI.proved SlotMoverAPI.proved BandAPI.proved IntervalAPI.proved
    HaveSpectrum.proved braidPrepTheory EvalGapKit.proved
    HaveWindow.proved HaveStabilizers.proved contactTheory HaveAtlas.proved haveSC
    haveCylRules rankQuotients EvalRank.proved TangentAPI.proved
    (fun _ => TotalOnKit.proved _) (fun _ => SlopeTensor.proved _)

theorem argument_grade : Arith.ChamberGrade := by
  exact Arith.ChamberGrade.proved

theorem HaveContactDepth.proved : HaveContactDepth := by
  let := Contact.Legwork.proved
  let := argument_grade
  exact Contact.contactDepth

theorem HaveLevelContact.proved : HaveLevelContact :=
  HaveContactDepth.proved.toHaveLevelContact

end OAI.NumberTheory.Langlands.FundamentalCurve
