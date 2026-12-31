module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Flare

/-!
# Periodization and forces

Tapering a physical history near the end, for analysis on the long cylinder.
Outside the physical half we can use the history's extension or (as needed
for the action) the reflected data; the distinction is made explicit.

* `tailPert`, `tailState`: tapered perturbation and its doubled graph
* `trailError`: tapered residual (first take residual, then taper)
* `clipError`: transfer of an equation defect to the action side
* `tailData`, `tailForce`: coefficient data, with the force expressed via
  polarization. This force includes both transferred defect and a
  contribution localized near the taper.

Compare ADS `ysetup`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Years CEFE
open scoped FastInstances FastInstances.Normed

/-- Transfer a residual difference to the action side. -/
def clipError [RawKit] [Period] (r : ESU → Res) : StateField :=
  projectPhase† (Pack.cf Pack.phase (doublePhase (fun p => pushError p (r p))))

/-- Action gradient before subtracting any force. Takes the
extracted phase values `z` as argument. -/
def induced [RawKit] [Period] [StagePt] [KitPt]
    (z : ESU → Ix.Phase → ℂ) (v : StateField) : StateField :=
  opK v + (1 / 6 : ℂ) • selfEnergy z v +
    (2 / 3 : ℂ) • selfEnergy ((1 / 2 : ℂ) • z) v

variable [Request] [Design] [Moment]

section
open Ultra

variable [RawKit] [StagePt] [Dial] [Fleet] [Strip.Seed] [Voyage] [UIdx]

/-- Contribution from the incoming strip. -/
def incomingAt (w : Control) : StateField :=
  clipError (Strip.headError (Strip.seed w))

def incoming [Aim] : StateField := incomingAt control

end

variable [Horizon]

/-- Left cutoff (between −0.8L and −0.4L) and
right cutoff (between `tT + 1.5 L` and `tT + 1.6 L`). -/
def tailGate (t : ℝ) : ℝ :=
  Real.smoothTransition (2 + 2.5 * (t / L)) *
    Real.smoothTransition (16 - 10 * ((t - tT) / L))

def taper {E : Type} [SMul ℝ E] (x : ESU → E) (p : ESU) :=
  tailGate (foldTime p.1) • x (foldTime p.1, p.2)

variable [StagePt]

/-- Tapered perturbation. Uses the extension on the second half. -/
def tailPert (f : ESU → Phase) := taper (f - pump)

def tailState (f : ESU → Phase) := doubleState (graph (tailPert f))

def trailError (f : ESU → Phase) := taper (residual f - residual pump)

def tailValues (f : ESU → Phase) := Pack.enc Pack.phase ∘ doublePhase (tailPert f)

def tailData (f : ESU → Phase) : StateField := Pack.cf Pack.state (tailState f)

def tailForce [RawKit] [KitPt] (f : ESU → Phase) : StateField :=
  induced (tailValues f) (tailData f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
