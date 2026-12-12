import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem

/-!
# Pulse theorem

Put the ingredients together. The integer circuit construction, the
propagation/tangent/secant price lower bound, and their integration
give low digits and high seeds. We include one more geometric split
on the seeds to facilitate upgrading them to full digits downstream.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Reflection.Mirror

/-- Pulse theorem (low digits and high seeds). -/
theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct Fan.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed Fan.splitting⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
