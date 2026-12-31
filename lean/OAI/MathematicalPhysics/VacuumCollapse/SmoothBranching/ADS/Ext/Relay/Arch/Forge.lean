module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# Forging the arch

See ADS rgeo ("Shooting with clearance" and subsequent arch construction).

Near the turn we work with a three-parameter family of rays given
by

* Y at turn (throughout we use the **sine** of latitude),
* R at turn (scaled radius, in units of the photon's narrow band),
* R velocity at turn.

We fix Y by the target pitch .08, then solve a contraction to place
both ends at desired points (one at a mouth corner on each side).
The tiny but positive turn velocity is critical. Thin families of
these rays give the three copies we use for the arch.

Here are definitions for this fixed part of the construction, in the
zoom field K. We also use some general formulas over a field, since
we'll want to run them a second time over the reals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc AxK Geod
open ZoomCalc.Cart (size)
open scoped Matrix

set_option genSizeOf false
set_option genInjectivity false

/-! ## Turning rays -/

/-- Parameters (Y, R, V) as in the file docstring. -/
abbrev Turn (A : Type) := A × A × A

/-- (Y,R) -/
abbrev Spot (A : Type) := A × A

/-- Three arch copies, in order of exposure of their top faces.
The one exposed bottom face is also of copy a. -/
inductive Copy
| a
| d
| e
deriving DecidableEq, Inhabited

variable {A : Type}

/-- The medium: photon scale S (spin/√3 ×2), metric. -/
structure Alloy (A : Type) where
  S : A
  g : Background A

section
variable [Field A]

/-- Hinge time, in affine parameter at the turn. -/
def Copy.hinge : Copy → A
| .a => -0.87
| .d => 0.5
| .e => 1.35

/-- Pitch with the given turn Y. -/
def pitchWith (rt : A → A) (y : A) : A := rt (1 - y^2)

def radialWith (rt : A → A) (y : A) : Vec4 A :=
  vec4 0 (pitchWith rt y) 0 y

namespace Alloy

variable (a : Alloy A) (rt : A → A)

def pointWith (p : Turn A) : Vec4 A :=
  (3+a.S*p.2.1) • radialWith rt p.1

def poiseWith (p : Turn A) : Vec4 A :=
  vec4 (rt 27) 0 0 0 + (a.S*p.2.2) • radialWith rt p.1

def west : Vec4 A := vec4 0 0 (-1) 0

def amountWith (p : Turn A) : A :=
  let v := a.poiseWith rt p
  let g := a.g (a.pointWith rt p)
  let b := Geod.bil g v west
  let h := Geod.bil g west west
  (-b + rt (b^2 - h * Geod.bil g v v)) / h

/-- Velocity, choosing the westgoing null root. -/
def aimWith (p : Turn A) : Vec4 A :=
  a.poiseWith rt p + a.amountWith rt p • west

def seedWith (p : Turn A) : Phase A :=
  let q := a.pointWith rt p
  (q, -(a.g q *ᵥ a.aimWith rt p))

end Alloy
end

section
variable [Zoom]

def pitch : K → K := pitchWith K.sqrt

def crown : K := pitch 0.08

def radial : K → Vec4 K := radialWith K.sqrt

/-- Sine of latitude. -/
def lat (x : Vec4 K) : K := x 3 / srad x

namespace Alloy
variable (a : Alloy K)

def point : Turn K → Vec4 K := a.pointWith K.sqrt

def amount : Turn K → K := a.amountWith K.sqrt

def aim : Turn K → Vec4 K := a.aimWith K.sqrt

def seed : Turn K → Phase K := a.seedWith K.sqrt

/-- Shot with affine time from the turn. -/
def ray (p : Turn K) (t : K) : Phase K :=
  sail a.g (a.seed p) t

def pos (p : Turn K) (t : K) : Vec4 K :=
  (a.ray p t).1

def Y (p : Turn K) (t : K) : K := lat (a.pos p t)

def R (p : Turn K) (t : K) : K := Round.R a.S (a.pos p t)

def spot (p : Turn K) (t : K) : Spot K :=
  (a.Y p t, a.R p t)

def τ (p : Turn K) (t : K) : K := Round.T (a.pos p t)

/-- Y-velocity in affine parameter. -/
def Y' (p : Turn K) (t : K) : K := difZ (a.Y p) t 1

def R' (p : Turn K) (t : K) : K := difZ (a.R p) t 1

end Alloy
end

/-! ## Steering and copying -/

/-- Input to the forge, including scales and the two target spots. -/
structure Forge (A : Type) extends Alloy A where
  d : A
  /-- Small parameter, with S about m¹⁰⁰⁰. -/
  m : A
  /-- Target on ascent (the higher of the two). -/
  up : Spot A
  /-- Target on descent. -/
  down : Spot A

/-- Unknowns: pair of times, R and V at turn. -/
abbrev Dial (A : Type) := (A × A) × A × A

namespace Dial

/-- Approximate center. -/
def center [Field A] : Dial A :=
  ((-1.570796326795, 1.570796326795), 0.050109738850, 0)

def turnWith (crown : A) (q : Dial A) : Turn A :=
  (crown, q.2)

def turn [Zoom] : Dial K → Turn K := turnWith crown

/-- Both targets determine velocity, jointly. -/
def fix [Field A] (q : Dial A) (a b : Spot A) : Dial A :=
  q - ((a.1, -b.1), 0.2 * (a.2+b.2), 0.2 * (b.2-a.2))

/-- Contraction domain. -/
def box [Zoom] : Set (Dial K) :=
  {q | size (q - center) ≤ 1e-9}

end Dial

namespace Forge

section
variable [Zoom] (f : Forge K)

/-- Solve for the unknowns by a contraction. -/
def adjust (q : Dial K) : Dial K :=
  q.fix (f.spot q.turn q.1.1 - f.up) (f.spot q.turn q.1.2 - f.down)

@[no_expose] def dial : Dial K := fixedZ f.adjust Dial.box

theorem dial_def : f.dial = fixedZ f.adjust Dial.box := Eq.refl _

def core : Turn K := f.dial.turn

/-- Tilt to make the determinant of the family stationary at the turn. -/
def tilt : K := difZ (f.R' f.core) 0 1 / difZ (f.Y' f.core) 0 1

end

/-- A loss in aperture vs velocity, for positive torque. -/
def μ [Field A] (f : Forge A) : A := f.m^9

/-- Direction along the little family for each copy. -/
def lineWith [Field A] (f : Forge A) (tilt : A) : Turn A :=
  (f.μ, tilt * f.μ, 1)

/-- Shifts for the different copies, adjusting R to obtain desired
crossings. -/
def stepWith [Field A] (f : Forge A) (tilt : A) : Copy → Turn A
| .a => (0,-1,0)
| .d => 0
| .e => (0.0001 : A) •
    ((0,-0.675,1.125) - (0.125 : A) • f.lineWith tilt)

variable [Request] [Design] [Block]

section
variable [Field A] (f : Forge A)

/-- Upper label. -/
def w : A := f.d ^ s 620

/-- Additional smallness relative to the aperture, and relative
to many powers of `w`. -/
def δ : A := f.d ^ s 621

/-- Lower label; the bottom faces of d and e are buried. -/
def bottom : Copy → A
| .a => -1.25 * f.w
| _ => -f.w

/-- Map a label to turn parameters. -/
def bendWith (core : Turn A) (tilt : A) (i : Copy) (x : A) : Turn A :=
  core + x • f.lineWith tilt + f.δ • f.stepWith tilt i

/-- We extend the trajectories a little beyond the target times. -/
def toe : A := f.d ^ s 612

end

variable [Zoom] (f : Forge K)

/-- Full time span to use. -/
def span : Set K :=
  Icc (f.dial.1.1 - 4*f.toe) (f.dial.1.2 + 4*f.toe)

def line : Turn K := f.lineWith f.tilt

def step : Copy → Turn K := f.stepWith f.tilt

def bend : Copy → K → Turn K := f.bendWith f.core f.tilt

/-- A core R graph at the shoulders on descent. It's used with y (the
latitude angle) roughly from .32 to .96. -/
def hook (y : K) : K :=
  let t := fixedZ (fun t => t + (f.Y f.core t - K.sin y)) (Icc 0.5 1.4)
  f.R f.core t

end Forge

/-! ## Labels

We also want the reference family including the two free
translations (time and longitude). Use labels (b,z,x), where
b fixes turn time up to an x-dependent adjustment.

The convention on x uses the actual aperture scale w as above;
e.g. the upper face is x=w. On encounters between two of the
copies, a determinant test tells us how their x labels differ.

The change to b instead of exact turn time is arranged so
the label x direction kills the momentum at the turn (hence also at
the hinge). This gives a particularly simple formula for a strip
coordinate. Geometry on these labels will be independent even of
the dynamic metric.
-/

section

def spin [Field A] (p : Vec4 A) : Vec4 A :=
  vec4 0 (-p 2) (p 1) 0

/-- Reference data for launching the copy from its hinge. -/
structure Pendant (A : Type) where
  /-- Pitch coefficient in the optics. -/
  cost : A → A
  /-- Position. -/
  q : DSL.Launch A → Vec4 A
  /-- Time component of momentum. -/
  gain : A → A
  /-- Velocity. -/
  lead : DSL.Launch A → Vec4 A

namespace Forge
variable [Request] [Design] [Block] [Zoom] (f : Forge K) (i : Copy)

/-- Seed phase at the turn. -/
def top (x : K) : Phase K := f.seed (f.bend i x)

def cost (x : K) : K :=
  let z := f.top i x
  (z.2 ⬝ᵥ spin z.1) / z.2 0

/-- Integrand for the clock adjustment. -/
def delay (x : K) : K :=
  let z := f.top i x
  (z.2 ⬝ᵥ difZ (fun y => (f.top i y).1) x 1) / z.2 0

/-- Clock adjustment. -/
def lag (x : K) : K :=
  integralZ (boxZ 0 x) (f.delay i)

/-- Time given by label. -/
def clock (l : DSL.Launch K) : K :=
  l 0 - f.lag i (l 2)

/-- Affine trajectory family. Later we shoot varying metrics and start
at the hinge; here we proceed from the turn as above, then apply the two
translations. -/
def arc (l : DSL.Launch K) (t : K) : Phase K :=
  let z := f.ray (f.bend i (l 2)) t
  (shiftT (f.clock i l) (rot (l 1) z.1), rot (l 1) z.2)

def pendant : Pendant K where
  cost := f.cost i
  q l := (f.arc i l i.hinge).1
  gain x := (f.top i x).2 0
  lead l := Geod.vel f.g (f.arc i l i.hinge)

end Forge
end

namespace Pendant

open DSL

section
variable [Field A] (p : Pendant A)

/-- Guide with ordinary normalization (not yet the one with the strip
potential). With the unperturbed metric it should track the original
rays, in particular with the same affine speed. -/
def guide (g : Background A) : Guide A where
  g := g
  q := p.q
  lead := p.lead
  j l := p.gain (l 2) • ![1, p.cost (l 2), 0]

end
end Pendant

namespace Forge
open DSL
variable [Request] [Design] [Block] [Zoom] (f : Forge K)
  (i : Copy) (g : Background K)

/-- Motion in a (possibly) perturbed metric, with affine parameter t
still measured relative to the turn of the reference metric. -/
def course (l : Launch K) (t : K) : Phase K :=
  ((f.pendant i).guide g).ride (l,t-i.hinge)

def center (l : Launch K) (t : K) : Vec4 K :=
  (f.course i g l t).1

end Forge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
