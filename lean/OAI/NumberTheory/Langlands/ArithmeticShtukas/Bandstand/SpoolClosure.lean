module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Fine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI.CueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections FundamentalCurve

theorem interpolationAPI : InterpolationAPI := by
  exact @fine
    Arith.HaveTiltTrick.proved
    SecantAPI.proved
    (by have := HaveDiagActual.proved; infer_instance)
    inferInstance
    Arith.DeviationAPI.proof
    Arith.SpCylAPI.proved
    GLift.CueAPI.proved
    KernelAPI.proved
    OptimizationAPI.proved
    FocusSlopeAPI.proved
    HaveContact.proved
    HaveRestoration.proved
    rankQuotients
    Arith.EvalRank.proved
    Arith.ChamberGrade.proved
    Arith.HaveCanSpec.proved
    HaveAtlas.proved
    LevelSourceAPI.proved
    TowerCompletionAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
