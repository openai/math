module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Bronze
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.CastBronze
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.BrewLaw.BeakerClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-! Activation closure. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications

public theorem BronzeLaw.proved : BronzeLaw := by
  refine @castBronze DG.roofLaw Galley.BrewLaw.proved Galley.inkLaw PIT.Rollout.tools
    sealLaw havePrismLaw _ ?_
  intros; infer_instance
