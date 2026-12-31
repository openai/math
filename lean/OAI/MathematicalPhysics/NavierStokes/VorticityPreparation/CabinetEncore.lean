module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Pins
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Ward
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue

/-! # A compatible pair of pulses

Given real and asymptotic winding geometry, synthesize the basic one-step
motion by a real performance `G`, whose projection (with time collars)
is the pulse of a deck. This will allow replay of the asymptotic timelines
over the reals with quantitative control.

On the real side we give a permit to use the pulse at different rotations,
sizes and timings; here the unit performance `G` does **not** already have
the time collars (inserted by `Booth.dress`).

On the asymptotic side we have precise matching of the motion and of the
Eulerian field (for the latter on spatial units).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind LayerGeneration LocalizedVorticity.Lens Filter
open scoped FastCol FastVector

/-- Permit to deploy `G` (synthesizing the step of twin `T`). -/
structure Permit (b : TierBudgets) (o : Booth) (duration : ℝ)
    (T : VortexWinding.Twin) (G : Motion) : Prop where
  move : G.IsMove
  endpoint : G 1 = T.sail 1
  dress (O : Axes) {R a z} :
    0 < R → R ≤ b.tierBudget 30000 → R⁻¹ ≤ b.tierBudget 30000 →
    duration ≤ z - a →
    (o.budget (b.tierBudget 60000)).Event a z (Booth.dress G O R a z) ∧
      (Booth.dress G O R a z).Bound o.P

structure Matches [Scale] (pulse : Play) (G : RepresentativeSequence Motion) : Prop where
  f ⦃u t y x⦄ : Represents u t → VRep y x →
    VRep (fun i => G i (3 * u i - 1) (y i)) (pulse.f t x)
  velocity ⦃u t y x⦄ : Represents u t → VRep y x → ‖x‖ ≤ 1 →
    VRep (fun i => (3 : ℝ) • (G i).velocity (3 * u i - 1) (y i))
      (VJet.ceval (pulse.cmd t) x)

structure BasePulse [p : Params] [Scale]
    (T : RepresentativeSequence VortexWinding.Twin) (pulse : Play)
    (G : RepresentativeSequence Motion) (δ : RepresentativeSequence ℝ) :
      Prop extends Matches pulse G where
  rapid : Rapid δ
  permit : Ev i, ∀ b o,
    Pinned (Scale.n i) b → Aperture b o → δ i ≤ o.ε →
      Permit b o (scalePower (-p.S 213.9) i) (T i) (G i)

open Cadence

class Record where
  G : RepresentativeSequence Motion
  δ : RepresentativeSequence ℝ

class Compatible [Params] [Scale] [Cabinet] [Encore] [Record] : Prop where
  twin : Encore.deck.twin = Cabinet.kit.t
  ratio : Encore.ratio = Cabinet.kit.s.scale
  pulse : BasePulse Cabinet.kit.T Encore.deck.pulse Record.G Record.δ

end VorticityPreparation.LaunchDepth

namespace VorticityPreparation.LayerGeneration

open Analysis.AsymptoticField LaunchDepth

/-- Booth error budget reserved for replay of the compatible pulse. -/
class Venue.Receipt [LayerGeneration.Venue] [Record] : Prop where
  covers : Ev i, Record.δ i ≤ (LayerGeneration.Venue.booth i).ε

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
