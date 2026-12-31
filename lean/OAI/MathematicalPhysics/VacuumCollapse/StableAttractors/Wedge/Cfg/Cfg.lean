module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.RetDefs

/-!
# Slow configurations

ESlow.3–4; compare [V] F1–3 and H6. The data model is a *frame* (strong
alignment variables) plus *remainder* (metric with cusp subtracted).
Instead of moving a rough field around in a nonlinear iteration, we work
in the corresponding moving chart: the remainder is stored in aligned
coordinates, though with **Eulerian** components.

Not stored: the *voices* (wave slots for cusp subtraction). Rather, we compute
these from the ray jets of the remainder and frozen settings by a retarded
rule. On specifying a message schedule we can then add back the cusp. In the
good regime the *host* metric thus formed shares the relevant ray jets.

Everything total. Frame conditions are *not* imposed on a raw `Cfg`: "aligned"
above refers to the variable system. Exact alignment is critical to
cancellations; `Trim` enforces it by modifying remainder and angle,
without changing the spatial pose.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Cyl

/-- Configuration: frame curve (pose and angle relative to Eulerian Gram–Schmidt)
and remainder field. Product type to use vector operations. -/
abbrev Cfg (c : Source.Config) := (ℝ → Source.Frame c) × TenF

namespace Cfg
variable {c : Source.Config} (x : Cfg c)

abbrev frame := x.1
abbrev pose (t : ℝ) := (x.frame t).1
abbrev angle (t : ℝ) := (x.frame t).2

/-- Composed remainder (Eulerian components). -/
abbrev rem := x.2

/-- Chart (aligned → Eulerian). -/
def chart := Source.chart x.pose

/-- Inverse chart. -/
def back := Source.unchart x.pose

/-- Eulerian field corresponding to rem. -/
def lab := x.rem ∘ x.back

/-- Aligned-axis metric value from rem. -/
def axis (t : ℝ) := x.rem (X.cons t focus)

/-- Frame slot derivative minus velocity. -/
def defect (b : Rates) (t : ℝ) : Source.Frame c :=
  deriv x.frame t - Source.frameVel (tensor x.lab) b t (x.frame t)

/-- Matching errors in Hamiltonian and spin. In good cases, the frame action
applied to minus the defect (see `Source.Frame.error_eq`). -/
def error (b : Rates) (t : ℝ) : Source.Frame c :=
  (x.frame t).error (deriv x.frame t) (tensor x.lab) b t

/-- Frame alignment test. Use with regularity conditions! -/
def Aligned (b : Rates) : Prop := x.defect b = 0

structure Periodic (L : ℝ) : Prop where
  frame : Function.Periodic x.frame L
  rem : Cyl.Periodic x.rem L

variable (b : Rates) (f : Frozen)

/-- Voice RHS; affine when regular. -/
def rhs (t : ℝ) (v : Source.Voices c) : Source.Voices c :=
  Source.voiceVel f x.lab b t (x.frame t, v)

/-- Linear part. -/
def system (t : ℝ) := fderiv ℝ (x.rhs b f t) 0

/-- Retarded wave slots. -/
def voices : ℝ → Source.Voices c :=
  Ode.ret (x.system b f) (fun t ↦ x.rhs b f t 0)

def slots (t : ℝ) : Source.Slots c :=
  (x.frame t, x.voices b f t)

/-- Cusp in the no-change-of-scale regime (otherwise may need an amplitude too).
Here and in `host`, `L` is the spacing used in the schedule (not the subtraction
depth). -/
def cusp (L : ℝ) (φ : Source.Schedule) : TenF :=
  fun y ↦ Source.cusp (x.axis (y 0)) (x.slots b f (y 0)) b L φ (y 0) (X.tail y)

/-- Host: put the cusp back in. -/
def host (L : ℝ) (φ : Source.Schedule) : TenF :=
  x.rem + x.cusp b f L φ

/-- Angle-only frame correction and remainder change. -/
def delta (a : ℝ → ℝ) (g : TenF) : Cfg c :=
  (fun t ↦ (0, a t), g)

/-- Componentwise velocity along a configuration path. -/
def velocity (u : ℝ → Cfg c) (p : ℝ) : Cfg c :=
  (fun t ↦ deriv (fun s ↦ (u s).frame t) p,
   fun y ↦ deriv (fun s ↦ (u s).rem y) p)

end Cfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
