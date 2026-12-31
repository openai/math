module

public import OAI.NumberTheory.Langlands.BraidPrep
import OAI.NumberTheory.Langlands.PrepAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem braidPrepTheory : BraidPrepTheory := by
  exact @BraidPrepTheory.assembled
    HaveTapeTransfer.proved
    modesTheory
    waveTheory
    Jet.SetupAPI.proved
    SlotsAPI.proved
    Arith.HaveTiltTrick.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
