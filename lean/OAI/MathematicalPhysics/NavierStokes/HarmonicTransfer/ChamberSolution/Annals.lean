module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PotentialsOfIncidentPortFields
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBudgetsAndTransport
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Request

/-!
# Annals

Returning a vortex in physical space for a given solver trial (`Prompt`).
From entry (with a little overlap) all the way through emission and
possible impulse.

Here is the low interface, not exposing anything about how the
layer is obtained from solver data.

* `AnnalsLaw`: equations, matching the idle variant before the kick.
* `ParcelLaw`: confinement and quantitative control.

See `Report` for construction-specific output.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set ThroughLayer

section
variable [Scale] [Capacity]

/-- The physical layers in slot units. -/
class Annals where
  layer : Prompt → Vortex

variable [Params] [MovingLoop] [MovingLoop.Wind]

/-- Incident velocity (charging plus veil). -/
def input (p : Prompt) (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  cgrad univ (fun x => MovingLoop.potential (t, x)) + Incident.slotVel p.trial.veil t

class AnnalsLaw [Annals] : Prop where
  historic {p : Prompt} : p.OK →
    (Annals.layer p).Historic (base hours) (fun s => input p s.1) Prod.snd
  idle {p : Prompt} : p.OK → ∀ s ∈ base hours, s.1 ≤ Slot.kick →
    Annals.layer p s = Annals.layer p.idle s

end

/-!
## Particles in the realized layers

Confinement including clearance of the beam center. Also costs of
layer fields, and linear amplification along the film. For the latter
two, these are piecewise bounds; the distinction matters for costs
as there can be very rapid time derivatives near the right end.
-/

variable [Scale] [P : Params] [Capacity]

abbrev parcelCost : ℝ := Real.exp (P.B 260)

variable [MovingLoop] [MovingLoop.Wind] [Annals]

/-- Particle and cost information. -/
structure Parcel (p : Prompt) : Prop where
  containment {s σ x} : (s, σ) ∈ base hours → Annals.layer p (s, σ) x ≠ 0 →
    Slot.clearance s x
  seed_small {s x} : s ∈ first → (Annals.layer p).Seed s x → cmag x ≤ 1e12
  price_first (q) : q ∈ base first → (Annals.layer p).Price parcelCost 1 q
  price_second (q) : q ∈ base second →
    (Annals.layer p).Price parcelCost (Slot.spanWidth q.1) q
  carries_first : (Annals.layer p).Carries parcelCost (input p) first
  carries_second : (Annals.layer p).Carries parcelCost (input p) second

class ParcelLaw : Prop where
  parcel {p : Prompt} : p.OK → Parcel p

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
