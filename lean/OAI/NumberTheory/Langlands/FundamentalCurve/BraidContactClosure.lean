module

public import OAI.NumberTheory.Langlands.ContactAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactTheory.ContactFusion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DiffusionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem contactTheory : ContactTheory := by
  exact @ContactTheory.fuse
    HaveTapeTransfer.proved
    modesTheory
    waveTheory
    Jet.SetupAPI.proved
    SlotsAPI.proved
    Arith.HaveTiltTrick.proved
    HaveTapeSource.proved
    FocusSlopeAPI.proved
    Jet.DegreeAPI.proved
    KernelAPI.proved
    rectangleTheory
    diffusionTheory
    Arith.LimitsAPI.proved
    Arith.DiagonalAPI.proved
    Arith.DeviationAPI.proof
    Arith.descentAPI
    BaseDescentAPI.proved
    BaseFormCompleteAPI.proved
    Arith.SlopeTensor.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
