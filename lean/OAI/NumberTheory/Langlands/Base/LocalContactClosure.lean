module

public import OAI.NumberTheory.Langlands.LocalContact
import OAI.NumberTheory.Langlands.Base.LocalContactProof
import OAI.NumberTheory.Langlands.FundamentalCurve.GreenClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MomentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

public theorem localContact (B : Base) [B.Valid] : B.LocalContact := by
  exact @LocalContact.collect B _
    Arith.haveGroupingKit
    Arith.HaveTiltTrick.proved
    HaveTapeTransfer.proved
    modesTheory
    waveTheory
    _root_.OAI.NumberTheory.Langlands.FundamentalCurve.artinLevelAPI
    _root_.OAI.NumberTheory.Langlands.FundamentalCurve.contactTheory
    _root_.OAI.NumberTheory.Langlands.FundamentalCurve.momentTheory
    _root_.OAI.NumberTheory.Langlands.FundamentalCurve.greenTheory

end OAI.NumberTheory.Langlands.Base
