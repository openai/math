module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fillet

/-!
# The rounded cut and fold ([V] Q0)

The meeting clocks are `t=0.47` (exterior), `τ=0` (interior).
Reverse tangent parametrization `s=t-0.47-τ` increases out along the fold,
from CH towards increasing launch radius. The fold marking
is `z=(2+s) • θ`, a smooth radial coordinate even on the rounded corner.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Fold

set_option autoImplicit false

def r0 : ℝ := 0.47

/-- Width of rounding. -/
def width : ℝ := 0.005

/-- Smooth positive part. -/
def ramp (s : ℝ) : ℝ := Fillet.ramp width s

/-- Signed defining function for the fold: rounded minimum of clock gaps. -/
def height (t τ : ℝ) : ℝ :=
  (t-r0) - ramp ((t-r0) - τ)

def s (z : X 3) : ℝ :=
  len z - 2

def t (z : X 3) : ℝ :=
  r0 + ramp (s z)

def tau (z : X 3) : ℝ :=
  ramp (-s z)

def r (z : X 3) : ℝ :=
  t z + tau z

/-- In early (τ, r θ)-coordinates, even in the exterior. -/
def early (z : X 3) : X 4 :=
  X.cons (tau z) (r z • ang z)

/-- Transition to launch coordinates for `width ≤ s z`. -/
def launch (z : X 3) : X 3 :=
  (r0 + s z) • ang z

/-- Transition from launch for `r0+width ≤ len x`. -/
def fold (x : X 3) : X 3 :=
  (2 + len x - r0) • ang x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Fold
