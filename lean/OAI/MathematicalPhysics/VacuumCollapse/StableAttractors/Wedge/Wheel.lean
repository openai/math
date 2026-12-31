module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Cfg.Cfg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpinDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame

/-!
# Wheel for strong alignment

Here are the actual formulas. All metric changes are made to Eulerian
components at Eulerian points (then stored in Cfg in chart variables).
`Wheel.Marker`: geometric observables used for the spin formula;
`Wheel.Lens`: per-time operation prescribing pose velocity change
and shear of the spatial angular metric; `Cfg.wind` and `Cfg.turn`:
use these changes to correct pose defect then angle defect.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Set Function Source Cyl ER Gauge

variable {c : Config}

namespace Wheel

/-- Gap damping. -/
def gap (b : Rates) := b.b 1 - b.b 0

def damper (b : Rates) : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-gap b) • .id ℝ ℝ

/-- Standard central ray in aligned coordinates. -/
def poleRay := Source.lift pole

/-- Lift to spacetime, preserving time. -/
def bar {n : ℕ} (B : Mat n) := Mat.prepend 1 0 B

def J (z : Pose c) := jac z.fwd focus

def stretch (s : ℝ) : Mat 2 := ![![1, s], ![0, 1]]

def shear (z : Pose c) (s : ℝ) : Mat 4 :=
  bar ((J z).mm ((bar (stretch s)).mm (J z).inv))

def push (z : Pose c) (w : Pose c) (y : X 3) : Mat 4 :=
  Mat.prepend 1 (z.dt w (z.back y)) (Mat.one 3)

/-- Pose + packed axial metric. -/
abbrev Marker (c : Config) := Pose c × Ten ℝ

namespace Marker
variable (m : Marker c)

def Valid := m.1.Valid ∧ Temporal (unpack m.2)

/-- Angular spatial metric in aligned chart. -/
def Q : Mat 2 := (Mat.pull (unpack m.2) (bar (J m.1))).slice.slice

/-- Coordinate encoding shear. -/
def r := m.Q 0 1 / m.Q 0 0

def scale := 2 * Real.sqrt m.Q.det / m.Q 0 0

/-- Screen transition angle. -/
def alpha := twistAngle (twist (unpack m.2) (bar (J m.1)) poleRay.2 m.1.ray.2)

end Marker

/-- Pose + metric tape. -/
abbrev Lens (c : Config) := Pose c × GTape c.arity

/-- Spatial cutoff, one near axis. -/
def cutoff : ContDiffBump focus := ⟨0.011, 2, by norm_num, by norm_num⟩

namespace Lens
variable (l : Lens c)

def marker : Marker c := (l.1, l.2.value)
def Valid := l.marker.Valid

/-- Taylor slice (model even if tape didn't actually come from a field). -/
def g (y : X 3) : Mat 4 :=
  unpack (l.2.evalAt (l.1.event 0) (X.cons 0 y))

variable (b : Rates) (a : Frame c)

/-- Rotate shearing action to Eulerian coordinates. -/
def gs (y : X 3) := (l.g y).pull (shear l.1 a.2)

/-- Reset time shift so desired velocity is attained. Goal for
*defect*: increase by a.1. -/
def offset : Pose c := poseVel (l.gs a) b l.1 - (poseVel l.g b l.1 - a.1)

def gb (y : X 3) := (l.gs a y).pull (push l.1 (l.offset b a) y)

def moved : Marker c := (l.1, pack (l.gb b a l.1.center))

/-- Metric correction (Eulerian variables). -/
def graft (y : X 3) : Ten ℝ := cutoff y • pack (l.gb b a y - l.g y)

/-- Metric correction (aligned variables). -/
def patch (y : X 3) : Ten ℝ := l.graft b a (l.1.fwd y)

/-- Angle correction. -/
def bend := (l.moved b a).alpha - l.marker.alpha

end Lens
end Wheel

namespace Cfg
open Wheel

variable (x : Cfg c)

def lens (t : ℝ) : Lens c :=
  (x.pose t, tape c.arity x.lab ((x.pose t).event t))

def marker (t : ℝ) := (x.lens t).marker

variable (b : Rates)

/-- `defect`, evaluated via metric tape formulation even when invalid
(for ease of proving shifts). -/
def ticket (t : ℝ) :=
  deriv x.frame t - frameVelTape
    (tape (c.N+1) (tensor x.lab) ((x.pose t).event t)) b (x.frame t)

/-- Instruction a: (pose defect increment, shear). -/
def tilt (a : ℝ → Frame c) : Cfg c :=
  delta (fun t ↦ (x.lens t).bend b (a t)) (fun y ↦
    (x.lens (y 0)).patch b (a (y 0)) (X.tail y))

/-- Required shear to increase angle defect by d, keeping pose exact. -/
def skewSolve (d : ℝ → ℝ) :=
  Ode.ret (damper b) (fun t ↦ (x.marker t).scale * d t)

/-- Correction setting pose. -/
def wind := x.tilt b fun t ↦ (-(x.ticket b t).1, 0)

/-- Correction to increase angle defect by d (pose exact). -/
def turn (d : ℝ → ℝ) := x.tilt b fun t ↦ (0, x.skewSolve b d t)

def fixSpin := x.turn b fun t ↦ -(x.ticket b t).2

end Cfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
