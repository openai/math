module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull

/-!
# Velocity runs and emission in aligned coordinates [V] F3

The identity and estimates use a *signal* obeying word laws, a conductor
obeying slot and scale velocities, and a linear wave operator matching the
aligned local linearized operator through D spatial jets at the focus.
All equations are local in time. See `Quiet` for the cancellation estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl ER Filter Topology

/-- Scene and slots for emission. -/
structure Conductor (c : Config) where
  f : Frozen
  g : TenF
  v : Rates
  s : ℝ → Slots c
  amp : ℝ → ℝ := fun _ => 1

/-- Local residual for the linearized operator. -/
def op (A : Wave.LinearEq IdS) (h : TenF) (x : X 4) : Ten ℝ :=
  pds [0, 0] h x - (A x).acc h x

namespace Conductor

variable {c : Config}

def pose (r : Conductor c) (t : ℝ) : Pose c := (r.s t).pose

/-- Aligned-to-Eulerian chart. -/
def phi (r : Conductor c) : X 4 → X 4 := chart r.pose

def psi (r : Conductor c) : X 4 → X 4 := unchart r.pose

def event (r : Conductor c) (t : ℝ) : X 4 := (r.pose t).event t

def metric (r : Conductor c) (t : ℝ) : Ten ℝ := r.g (r.event t)

/-- Scale correction rate. -/
def mu (r : Conductor c) (t : ℝ) : ℝ :=
  -1 - Raw.z (r.f.a (r.event t)) ⬝ᵥ deriv r.event t

/-- Singular wave, uncut. -/
def emit (r : Conductor c) (f : Signal) (x : X 4) : Ten ℝ :=
  r.amp (x 0) • singular (r.metric (x 0)) (r.s (x 0)) (fun w => f w x)

/-- Model coefficients in aligned chart. -/
def aligned (r : Conductor c) : Wave.LinearEq IdS :=
  Wave.LinearEq.align (r.f.eWave r.g) r.phi

/-- At-point conditions for velocity, with one spare derivative of scene. -/
structure Plays (r : Conductor c) (t : ℝ) : Prop where
  usable : Usable (c.arity + 1) r.f r.g r.v t (r.s t)
  slots : HasDerivAt r.s (velocity r.f r.g r.v t (r.s t)) t
  amp : HasDerivAt r.amp (r.mu t * r.amp t) t

/-- Working coefficients agree spatially through required order, at the focus. -/
def Matches (r : Conductor c) (A : Wave.LinearEq IdS) (t : ℝ) : Prop :=
  tape c.D (Wave.slice A t) focus = tape c.D (Wave.slice r.aligned t) focus

end Conductor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
