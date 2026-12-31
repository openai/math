module

public import OAI.NumberTheory.Langlands.BraidPersistence
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactPersistenceAPI.CarryAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem contactPersistenceAPI : ContactPersistenceAPI := by
  exact @ContactPersistenceAPI.assemble
    HaveTapeTransfer.proved
    modesTheory
    waveTheory
    Jet.SetupAPI.proved
    SlotsAPI.proved
    Arith.HaveTiltTrick.proved
    Arith.HaveCanSpec.proved
    TapeMap.PhaseAPI.proved
    contactTheory
    Arith.EvalMPAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
