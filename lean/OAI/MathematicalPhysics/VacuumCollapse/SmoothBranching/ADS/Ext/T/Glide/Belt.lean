module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideMagnitude

/-!
# Fixed meridian coordinates on a lane

Use `Belt` for either the Block or Scenario scales, and `BeltR` for
explicit real coordinates. (For meridian coordinates of the group see
`T.Atlas`; for scales see `T.Magnitude`.)

The geometry is independent of the glider construction.

Length unit len = D ⋅ L. Chart coordinates have that scale;
on the fiber the chart also normalizes time and longitude
for approximate orthonormality. `send` is the version without
fiber scaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage
open scoped Matrix

structure Belt [Zoom] where
  mag : Magnitude
  lane : Lane

namespace Belt

abbrev base [Zoom] (lane : Lane) : Belt := ⟨.base, lane⟩

variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom] (b : Belt)

def len : K := b.mag.D * K.real (Loop.L b.lane)
def origin : KV 2 := vec2 (b.mag.D * K.real (Loop.r b.lane)) 0

/-- Meridian coordinates of Atlas. -/
def x (z : KV 2) : KV 2 := b.origin + b.len • z
def z (x : KV 2) : KV 2 := b.len⁻¹ • (x - b.origin)

def toPolar (z : KV 2) : KV 2 := b.mag.mer (b.x z)
def ofPolar (p : KV 2) : KV 2 := b.z (b.mag.unmer p)

def polar (t y : K) (z : KV 2) : KV 4 := stack2 (vec2 t y) (b.toPolar z)

/-- From time, longitude, meridian z to Cartesian. -/
def send (t y : K) (z : KV 2) : KV 4 := AxK.polar (b.polar t y z)
def jac (t y : K) (z : KV 2) : KMat 4 4 :=
  AxK.polarJac (b.polar t y z) * diag2 1 (b.len • b.mag.merJac (b.x z))

def find (X : KV 4) : KV 2 := b.ofPolar (vec2 (AxK.srad X) (AxK.latitude X))

/-- Unboosted chart. -/
def chart (q : KV 4) : KV 4 :=
  b.send (b.len * K.real (√3) * q 0) (b.len / 3 * q 1) (bot2 q)

/-- Jacobian of unboosted chart divided by len. -/
def frame (t y : K) (z : KV 2) : KMat 4 4 :=
  AxK.polarJac (b.polar t y z) *
    diag2 (Matrix.diagonal (vec2 (K.real (√3)) (1/3))) (b.mag.merJac (b.x z))

def pull (g : KV 4 → KMat 4 4) (t y : K) (z : KV 2) : KMat 4 4 :=
  (b.frame t y z)ᵀ * g (b.send t y z) * b.frame t y z

/-- For a toric metric. -/
def met (g : KV 4 → KMat 4 4) (z : KV 2) : KMat 4 4 :=
  b.pull g 0 0 z

/-- In meridian z coordinates we use the interior of the box. -/
def box : Set (KV 2) := {z | ∃ a ∈ Loop.box b.lane, Shadows z a}

/-- Region of Cartesian. -/
def area : Set (KV 4) := {X | ∃ z ∈ b.box, ∃ t y, b.send t y z = X}

end Belt

structure BeltR where
  pow : ℝ → ℝ
  lane : Lane

namespace BeltR

variable [Request] [Design] [Block] [Ridge] [Loop] (b : BeltR)

/-- At a given world (index in the block). -/
def world (u : UIdx) (lane : Lane) : BeltR := ⟨fun t => (@Block.scale _ _ _ u)^t, lane⟩

abbrev s := b.pow sVal
abbrev D := b.pow DVal

def rad : ℝ := 3 + b.s * ridgeR
def spin : ℝ := √3 * b.s / 2
def mer := Atlas.Raw.mer b.spin b.rad
def unmer := Atlas.Raw.unmer b.spin b.rad
def scaleR (x : ℝ) : ℝ :=
  √(Kerr.delta b.spin (Atlas.Raw.radius b.spin b.rad x)) / b.rad
def merJac (x : V 2) : Mat 2 2 := Matrix.diagonal (vec2 (b.scaleR (x 0)) b.rad⁻¹)

def len : ℝ := b.D * Loop.L b.lane
def origin : V 2 := vec2 (b.D * Loop.r b.lane) 0

/-- Meridian coordinates of Atlas. -/
def x (z : V 2) : V 2 := b.origin + b.len • z
def z (x : V 2) : V 2 := b.len⁻¹ • (x - b.origin)

def toPolar (z : V 2) : V 2 := b.mer (b.x z)
def ofPolar (p : V 2) : V 2 := b.z (b.unmer p)

def polar (t y : ℝ) (z : V 2) : V 4 := stack2 (vec2 t y) (b.toPolar z)

/-- From time, longitude, meridian z to Cartesian. -/
def send (t y : ℝ) (z : V 2) : V 4 := Ax.polar (b.polar t y z)
def jac (t y : ℝ) (z : V 2) : Mat 4 4 :=
  Ax.polarJac (b.polar t y z) * diag2 1 (b.len • b.merJac (b.x z))

def find (X : V 4) : V 2 := b.ofPolar (vec2 (Ax.srad X) (Ax.latitude X))

/-- Unboosted chart. -/
def chart (q : V 4) : V 4 :=
  b.send (b.len * √3 * q 0) (b.len / 3 * q 1) (bot2 q)

/-- Jacobian of unboosted chart divided by len. -/
def frame (t y : ℝ) (z : V 2) : Mat 4 4 :=
  Ax.polarJac (b.polar t y z) *
    diag2 (Matrix.diagonal (vec2 (√3) (1/3))) (b.merJac (b.x z))

def pull (g : V 4 → Mat 4 4) (t y : ℝ) (z : V 2) : Mat 4 4 :=
  (b.frame t y z)ᵀ * g (b.send t y z) * b.frame t y z

/-- For a toric metric. -/
def met (g : V 4 → Mat 4 4) (z : V 2) : Mat 4 4 :=
  b.pull g 0 0 z

end BeltR

/-- Coherence predicate: a symbolic and a raw coordinate specification
agree in their scales and lane. -/
structure Belt.Link [Zoom] (b : Belt) (r : Hy BeltR) : Prop where
  pow (t : ℝ) : Reads (b.mag.pow t) (r.pow t)
  lane : Ev (r.lane = b.lane)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
