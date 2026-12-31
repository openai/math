module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.OnTail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Motion
public import OAI.NumberTheory.Langlands.ED.Standard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.AlignmentAmbientStability
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.StabilityAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-! Stability for ambient extensions: closure with standard ED. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ArithmeticIntersections Arith
open scoped ED.Standard

variable {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} {S : Arith} [S.Ambient] {Q : PrimePlaces S} {f : Map B.R S}

attribute [local instance]
  HaveTiltTrick.proved
  HaveTapeTransfer.proved
  modesTheory
  EvalMPAPI.proved
  TapeMap.PhaseAPI.proved
  TapeMap.CoreMapAPI.proved
  CoreAPI.proved
  ReflectionAPI.proved
  StabilityAPI.standard
  Jet.SetupAPI.proved
  OptimizationAPI.proved
  heightAPI
  Resolutions.proved
  BasedLifts.proved
  BasedUniqueAPI.proved
  BasedTestAPI.proved
  RegularResolutionAPI.proved
  LimitsAPI.proved
  DiagonalAPI.proved
  FormCompleteAPI.proved

public theorem along_ambient (hm : m.IsLevel) (hf : f.Strong)
    (place : ∀ a, f.place (B.P.place a) = Q.place a)
    (spec : ∀ a, (Q.spec a).Good) :
    (m.extend f Q).IsLevel ∧ Along f m (m.extend f Q) ∧ OnTail f m (m.extend f Q) := by
  exact level_extend hm hf place spec

public theorem stability_ambient {n : PrimeMotion Q G}
    (hm : m.IsLevel) (hn : n.IsLevel) (hf : f.Strong) (tail : OnTail f m n) :
    Stable m.D B.scalar n.D (fun a => f.cT.mapUnit (B.scalar a)) hf ∧
    modeMeasure m.retainedᶜ m.law = modeMeasure n.retainedᶜ n.law := by
  exact ⟨stable_ambient hm hn hf tail valid_model, tail.modeMeasure hm hn⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
