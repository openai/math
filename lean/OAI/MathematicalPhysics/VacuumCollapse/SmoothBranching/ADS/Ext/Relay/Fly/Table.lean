module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Defs

/-!
# Glider connector pencils: the central geometry

We use the gliders of the stationary metric to specify the launches,
but actually design the pencils for slightly different metrics.
We pair pencils for reversal: an arc with its opposite across the
equator, or, on the short arcs, with itself. So a *shape* (we use
`Model` below) includes both reversal partners (`false` = first,
`true` = reversed).

This file has launch vocabulary. Cf. ADS rgeo; a useful convention here
is a little pitch-dependent shift in the two stationary Killing
variables. It simplifies working with exact twists and screen columns
even in pencils carrying many tiles.

Labels are always for a launch on the first partner arc — the other
partner then uses reversal. The three labels are

* z and t (both before adding shifts),
* −p for pitch p.

We use x (depth corresponding to pitch p) to specify several quantities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Geod

/-- Pairs of arcs. -/
inductive Model
  | right | left | long
deriving Inhabited, DecidableEq

def Model.leg : Model → Bool → Leg
  | .right, _ => .right
  | .left, _ => .left
  | .long, false => .north
  | .long, true => .south

open DSL

section
variable {R : Type} [Field R] (b : Ann R)

/-- Label depth. -/
def level (l : Launch R) := b.x (-l 2)

/-- Slope at depth x. -/
def slope (x : R) := (b.uz + b.atDepth x * b.vz) / b.ut

end

/-- Table for one model; depends on the stationary geometry, not on the
nominal metric. -/
structure Table (R : Type) where
  /-- Launch. -/
  q : Bool → Launch R → Vec4 R
  lead : Bool → Launch R → Vec4 R
  /-- Shifts in t and z. -/
  shiftT : R → R
  shiftZ : R → R
  /-- The z component of the restricted covector (at unit modulation). -/
  axial : R → R
  /-- Coefficient used in screen torque. -/
  knob : R

/-- Builder. There can be an additional resolution parameter in the raw
builder, e.g. for computing derivatives. -/
structure Printer where
  tables [Zoom] : Hall K → Model → Table K
  raw : ℝ → Hall ℝ → Model → Table ℝ

namespace Table
section
variable {R : Type} [Field R] (p : Table R) (b : Ann R)

/-- Guide used for shooting from the launch. The restricted covector
can be modulated by F. -/
def guide (g : Background R) (e : Bool) (F : R → R) : Guide R where
  g := g
  q := p.q e
  lead := p.lead e
  j l :=
    let x := level b l
    (F x * p.axial x) • ![1, -slope b x, 0]

end

section
variable {R : Type} [Field R] (p : Table R) (b : Ann R)

/-- Launch in chart coordinates; c is the hinge angle. -/
def origin (e : Bool) (c : R) (l : Launch R) : Vec4 R :=
  ![Wing.sign e * (l 1 + p.shiftT (level b l)),
    Wing.sign e * (l 0 + p.shiftZ (level b l)), -l 2, c]

/-- Stationary glider in chart coordinates (explicit last coordinates). -/
def track (e : Bool) (c : R) (a : Coord R) : Vec4 R :=
  let u := -a.1 2
  let dt := Wing.sign e * a.2
  let y := b.gauss u (b.ungauss u (p.origin b e c a.1) + dt • ![b.τ u, b.dz u, 0, 1])
  ![y 0, y 1, u, c + dt]

end
end Table

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
