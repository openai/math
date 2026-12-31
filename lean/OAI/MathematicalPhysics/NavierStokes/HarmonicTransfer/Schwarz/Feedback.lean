module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exchange
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.JumpOperatorOnFields
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.CoreScaleGeometry

/-!
# The globally jumped change and its feedback to the cylinder

Patch the changes of vacuum jumps exactly with a cutoff at switch
scale. The result is the global jump change, evaluated as the two air columns `world` or
as physical field by applying `EmissionCurve.sea` to `patch`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

variable [Scale]

variable [ExRad] [EmissionCurve] [Inflator]

/-- In the overlapping patch region, the desired jumps of changes are small. -/
def ValleySmall (d : Delta) : Prop :=
  ∀ (s : Segment), ∀ x ∈ s.zone Valley,
    ‖s.jumpP (d.both s) x‖ ≤ cost (-1.78) ∧ ‖s.jumpF (d.both s) x‖ ≤ cost (-1.78)

/-- Input for the feedback operation: cylinder solution changes
with valley condition; and trial end jumps. -/
structure Inlet (d : Delta) (e : EchoEnd) : Prop where
  ready : d.Ready
  valley : ValleySmall d
  ends : e.Valid

/-- Global jump change: switch between cylinder and end. -/
def patch (d : Delta) (e : EchoEnd) (s : Segment) :
    TrigonometricField s.skin × TrigonometricField s.skin :=
  ((1 - s.switch) * s.jumpP (d.both s) + s.switch * e.j s,
   (1 - s.switch) * s.jumpF (d.both s) + s.switch * e.d s)

def world (d : Delta) (e : EchoEnd) : Atmosphere :=
  fun s i => EmissionCurve.solve i (patch d e s)

variable [Params]

/-- Control of the global change. Near center, velocity agreement with
deep self up to small error. Away from center, small velocities.
We also need time width there for the larger joined solution. -/
structure WorldFit (d : Delta) (e : EchoEnd) : Prop extends AtmosphereOK (world d e) where
  blank (side) : AirBlank fun s => world d e s side
  pot (s side) : ‖(world d e s side).φ‖ ≤ cost 6
  vel (s side) : ‖(world d e s side).v‖ ≤ cost 0.3
  jumpP (s : Segment) : s.jumpP (world d e s) = (patch d e s).1
  jumpF (s : Segment) : s.jumpF (world d e s) = (patch d e s).2
  real (s) : star (patch d e s) = patch d e s
  zero (s : Segment) : ∀ x ∈ s.skin.dom, Overlap x.1.1 →
    (patch d e s).1 x = 0 ∧ (patch d e s).2 x = 0

  remote (s : Segment) : ∀ t ∈ s.tile.dom, ∀ x ∈
    EmissionCurve.Shoal.domain, scalePowerNorm 0.097 ≤ ‖x‖ →
    ‖(EmissionCurve.sea t x (patch d e s)).2‖ ≤ cost (-1.7)
  near (s : Segment) : ∀ t ∈ s.tile.dom, ∀ x ∈ EmissionCurve.Shoal.domain, ‖x‖ ≤ scalePowerNorm 0.1 →
    ‖(EmissionCurve.sea t x (patch d e s)).2 -
      cgrad Set.univ (fun y => (d.total (EmissionCurve.rimSide x)).deep s (t, y))
        (x + (U * t) • asymptoticUnitVec 2)‖ ≤
      cost (-1.7)
  rate (s : Segment) : ∀ t ∈ s.tile.dom, ∀ x ∈
    EmissionCurve.Shoal.domain, scalePowerNorm 0.097 ≤ ‖x‖ →
    JetBound {v | ‖v‖ ≤ (s.tFreq t)⁻¹}
      (fun u => (EmissionCurve.sea u x (patch d e s)).2) t (scalePowerNorm 1)

/-!
## Returning the through discrepancy to the cylinder

The discrepancy is global minus self (center), on the **inner**
side. It provides both a through correction used commonly for both
sides of the cylinder vacuum, and a tell (observed jet at center).
This should be combined with the incident-change correction.
-/

variable [Capacity]

/-- Observation of the change at the bore center. -/
def telling (d : Delta) (e : EchoEnd) (l : ObsKey degree) (t : 𝓡) : 𝓒 :=
  observe degree (fun x => (EmissionCurve.sea t x (patch d e .full)).2)
    ((-(t * U)) • asymptoticUnitVec 2) l -
  observe degree (cgrad Set.univ fun x => (d.total .inner).deep .full (t, x)) 0 l

variable [Echo]

/-- Common-field prescription from the jump solve (excluding incident). -/
def feedback (d : Delta) (e : EchoEnd) : Common :=
  echo (fun s => world d e s .inner - d.self .inner s)
    (fun l => TrigonometricField.build _ (telling d e l))

structure FeedbackFit (d : Delta) (e : EchoEnd) : Prop where
  fit : (feedback d e).Fits (cost 6) (cost (-1.7))
  ring (s) :
    AtRing (scalePowerNorm 0.102) (world d e s .inner - d.self .inner s) ((feedback d e).pair s)
  tell (l) : ∀ t ∈ timeTile.dom, (feedback d e).tell l t = telling d e l t

/-- Global jump and feedback outputs, respecting discs. -/
class FeedbackAPI : Prop where
  world_fit {d e} : Inlet d e → WorldFit d e
  patch_disc {d : 𝓡 → Delta} {e : 𝓡 → EchoEnd} (hd : Disc d) (he : Disc e) (s) :
    Disc (fun z => patch (d z) (e z) s)
  world_disc {d : 𝓡 → Delta} {e : 𝓡 → EchoEnd} (hd : Disc d) (he : Disc e) :
    Disc (fun z => world (d z) (e z))

  feedback_fit {d e} : Inlet d e → FeedbackFit d e
  feedback_disc {d : 𝓡 → Delta} {e : 𝓡 → EchoEnd}
      (h : ∀ z, ‖z‖ < 1 → Inlet (d z) (e z)) (hd : Disc d) (he : Disc e) :
    Disc (fun z => feedback (d z) (e z))

export FeedbackAPI (world_fit patch_disc world_disc feedback_fit feedback_disc)

end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
