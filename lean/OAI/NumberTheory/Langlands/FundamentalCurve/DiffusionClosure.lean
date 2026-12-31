module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LieDiffusionVanishing.LevelStatement
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiffusionTheory.DiffusionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Proof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI.Tilt
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI.Degree
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure

/-!
# Closure: vanishing of diffusion
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Jet

attribute [local instance]
  HaveTapeTransfer.proved modesTheory tinyTheory waveTheory
  KernelAPI.proved
  SetupAPI.proved TiltAPI.proved DegreeAPI.proved
  rectangleTheory

theorem diffusionTheory : DiffusionTheory := by
  exact Diffusion.proof

theorem lieDiffusionVanishing : LieDiffusionVanishing := by
  let := diffusionTheory
  exact Diffusion.level_vanishing

end OAI.NumberTheory.Langlands.FundamentalCurve
