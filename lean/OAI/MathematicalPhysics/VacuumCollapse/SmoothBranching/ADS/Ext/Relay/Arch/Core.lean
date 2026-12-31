module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Forge

/-!
# Arch core

Interface for the persistent part of the geometry in `Arch.Forge`: solving
the shooting problem and the geometry of the resulting curve in the
meridian and of its narrow beams (our three copies, with specific
exposure switches). Also the associated reference trajectories for
the optical calculations.

There are two stages:

* Prove that both targets are hit, about a quarter revolution from
  the turn on each side, with some estimates of position and velocity.
* With a reversibility assumption now available for the ascending
  branch: show strict positivity of the velocity at the turn, and
  more generally sufficient transversality throughout the arch.

All this is at the level of the reference metric and abstract target
points; it doesn't use the details of gliders, caps or the origin of
the metric.

See ADS rgeo ("Shooting with clearance").
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Block]

namespace Forge

/-- Price of persistent calculations. -/
def fee (dw : ℝ) (slot : ℚ) : ℝ :=
  dw * s slot

section
variable [Zoom]

/-- Targets. The vertical separation is somewhere around
d to the power in slot 610. The difference in R's is allowed to
be much larger than that separation, but only on one side. -/
structure Targets (f : Forge K) : Prop where
  y_low : f.m^1955 ≤ f.down.1
  y_high : f.up.1 ≤ f.m^1945
  up_R : |f.up.2 - 0.005| ≤ 1e-13
  down_R : |f.down.2 - 0.005| ≤ 1e-13
  step : f.d^(s 610.1) ≤ f.up.1 - f.down.1
  slant : f.up.2 - f.down.2 ≤ 0.001 * (f.up.1 - f.down.1)
  dist : size (f.up - f.down) ≤ f.d^(s 609.9)

/-- Scale assumptions, with a real-exponent dial for convenience. -/
structure Tiny (f : Forge K) (dw : ℝ) : Prop where
  d_pos : 0 < f.d
  d_le : f.d ≤ 0.5
  exact_d : ExactPrice dw f.d
  now : dw = 0 ∨ dw = 1
  dial :
    ∃ e : ℝ → K,
      Antitone e ∧ (∀ r, 0 < e r) ∧ (∀ p q, e (p+q) = e p * e q) ∧
      f.d = e 1 ∧ f.m = e (s 400 / 1000) ∧
      f.S = e (s 400 - s 300/2)

/-- Input at persistence cost dw. -/
structure Primed (f : Forge K) (dw : ℝ) : Prop extends Targets f, Tiny f dw where
  toric : ∀ x ∈ Round.band, ToricAt f.g x
  width : UniformZ (fee dw 600) f.g
  fourth (x) : x ∈ Round.band → ∀ v, size v ≤ 1 →
    size (iterZ 4 f.g x v) ≤ (f.d^s 600)⁻¹
  supply :
    ∃ E C : K, 1 ≤ C ∧ C * f.m ≤ 1 ∧
      Round.Profile f.m f.S E f.g ∧ Round.Service C f.m f.S E f.g

/-! ## First solve -/

variable (f : Forge K)

/-- Meridian velocity. -/
def vector (p : Turn K) (t : K) : Spot K :=
  (f.Y' p t, f.R' p t)

/-- Meridian velocity per unit T. -/
def heading (p : Turn K) (t : K) : Spot K :=
  (Round.pace f.g (f.ray p t))⁻¹ • f.vector p t

/-- Estimates about the path itself. -/
structure Trace (p : Turn K) (t : K) : Prop where
  time : |t| ≤ 1.571
  reaches : Reaches f.g (f.seed p) t
  frame : Round.Frame f.S f.g (f.ray p t)
  hol_pos : HolAt (f.pos p) t
  deriv : difZ (f.pos p) t 1 = Geod.vel f.g (f.ray p t)
  hol_Y : HolAt (f.Y p) t
  hol_R : HolAt (f.R p) t
  y : |f.Y p t - crown * K.cos t| ≤ 1e-7
  y' : |f.Y' p t + crown * K.sin t| ≤ 1e-7
  r : |f.R p t - (0.08 - 0.02989026115 * Round.cosh t)| ≤ 1e-7
  r' : |f.R' p t + 0.02989026115 * Round.sinh t| ≤ 1e-7
  y_range : f.Y p t ∈ Icc (f.m^1956) 0.997
  r_range : f.R p t ∈ Icc 0.00499 0.05012

/-- First results of steering. -/
structure Drawn : Prop where
  box : f.dial ∈ Dial.box
  sky : f.spot f.core f.dial.1.1 = f.up
  ground : f.spot f.core f.dial.1.2 = f.down
  west : f.amount f.core ∈ Icc 2.99 3.01
  launch : Geod.vel f.g (f.seed f.core) = f.aim f.core
  path (t) : t ∈ f.span → f.Trace f.core t
  /-- For reversing the ascender: seeds with small changed velocity. -/
  seeds (v : K) (hv : |v| ≤ 1e-6) :
    let p := (f.core.1, f.core.2.1, v)
    Round.Seed f.S f.g (f.seed p) ∧ f.amount p ∈ Icc 2.99 3.01

/-- Reversal on the ascending side. With turn velocity changed and a
small affine rescaling, its meridian projection exactly retraces. -/
def Mirror : Prop :=
  ∃ r ∈ Icc (0.999 : K) 1.001,
    ∀ t ∈ f.span, t ≤ 0 →
      f.spot f.core t = f.spot (f.core.1, f.core.2.1, -(f.core.2.2/r)) (-t*r)

/-! ## Copies -/

/-- Width for geometry, considerably more than the width w of a beam. -/
def breadth : K := f.d ^ s 617

def cross (u v : Spot K) : K :=
  u.2 * v.1 - u.1 * v.2

variable (i : Copy)

/-- Meridian trajectory at label x of copy i. -/
def lineSpot (x t : K) : Spot K := f.spot (f.bend i x) t

/-- Its velocity. -/
def lineVel (x t : K) : Spot K := f.vector (f.bend i x) t

/-- Label direction. -/
def lineDir (x t : K) : Spot K :=
  difZ (fun y => f.lineSpot i y t) x 1

/-- Geometry estimate at label x. -/
structure Needle (x t : K) : Prop extends f.Trace (f.bend i x) t where
  hol : HolAt (Function.uncurry (f.lineSpot i)) (x,t)
  det : f.d^s 611 ≤ cross (f.lineVel i x t) (f.lineDir i x t)
  dir : size (f.lineDir i x t - (0,Round.sinh t)) ≤ 1e-7
  offset :
    size (f.lineSpot i x t - f.spot f.core t - (0,x*Round.sinh t)) ≤
      1e-7 * |x| + 10 * f.δ

def gap : K := f.d ^ s 622
def tip : K := f.d ^ s 615

/-- Geometry where two copies at labels x and y are within d
to power slot 623 in the meridian. For comparing their upper faces,
smaller label means deeper inside.

The comparisons for A,D exchange right near the turn; there E is
behind. E takes over on descent around 0.82.

Each comparison uses a particular order of copies i,j; we give a
crossing estimate with a sign, for cases with labels close. The
signs are chosen for convenience: e.g. as t (affine time for A)
increases through the A-D crossing, the label one would read in D
is *decreasing*: cross(A,D) positive.
-/
structure Skew (j : Copy) (x y t u : K) : Prop where
  dist : |x-y| + |t-u| ≤ f.d^s 620.9
  angle : i ≠ j → f.gap ≤
    size (f.heading (f.bend i x) t - f.heading (f.bend j y) u)
  ad : i = .a → j = .d →
    (t ≤ -f.tip → x + f.gap < y) ∧
    (f.tip ≤ t → y + f.gap < x) ∧
    (|x-y| ≤ f.gap → f.gap ≤ cross (f.lineVel i x t) (f.lineVel j y u))
  ae : i = .a → j = .e →
    (t ≤ 2*f.tip → x + f.gap < y) ∧
    (0.01 ≤ t → y + f.gap < x) ∧
    (|x-y| ≤ f.gap → f.gap ≤ cross (f.lineVel i x t) (f.lineVel j y u))
  de : i = .d → j = .e →
    (-2*f.tip ≤ t → t ≤ 0.81 → x + f.gap < y) ∧
    ((t ≤ -0.01 ∨ 0.83 ≤ t) → y + f.gap < x) ∧
    (|x-y| ≤ f.gap → t < 0 → f.gap ≤ cross (f.lineVel j y u) (f.lineVel i x t)) ∧
    (|x-y| ≤ f.gap → 0 ≤ t → f.gap ≤ cross (f.lineVel i x t) (f.lineVel j y u))

/-! ## Hook: local graph on descent -/

/-- Information about the hook, for crossings with other layers. -/
structure Hook (dw : ℝ) : Prop where
  lifts : LiftsOn f.hook (Icc 0.30 0.98)
  hol {y} : y ∈ Icc (0.31 : K) 0.97 → Hol f.hook (disc (fee dw 607) y)
  curve {y} : y ∈ Icc (0.30 : K) 0.98 →
    ∃ t ∈ Icc (0.5 : K) 1.4,
      f.spot f.core t = (K.sin y, f.hook y) ∧
      difZ f.hook y 1 = f.R' f.core t / f.Y' f.core t * K.cos y
  /-- On descent, R minus hook is governed by x; on ascent
  these points of the copies are well below. -/
  compare (k : Copy) {y x t : K} :
    y ∈ Icc (0.30 : K) 0.98 → |x| ≤ f.breadth → t ∈ f.span →
    |(f.lineSpot k x t).1 - K.sin y| ≤ f.δ →
    (0 ≤ t → |(f.lineSpot k x t).2 - f.hook y - x * Round.sinh t| ≤
      1e-4 * |x| + 100*f.δ) ∧
    (t ≤ 0 → (f.lineSpot k x t).2 + f.d^s 611 ≤ f.hook y)

/-! ## Reference arcs -/

/-- Reference chart, in ruling coordinates (the last coordinate is
affine time from the turn). -/
def chart (a : Coord K) : Vec4 K := (f.arc i a.1 a.2).1

def tangent (a : Coord K) : Vec4 K :=
  Geod.vel f.g (f.arc i a.1 a.2)

def meridian (x : K4) : Spot K := (lat x, Round.R f.S x)

/-- Reference data as needed to launch the beams from hinges. -/
def goods {A : Type} (p : Pendant A) (l : DSL.Launch A) :=
  (p.cost (l 2), p.q l, p.gain (l 2), p.lead l)

/-- Normalized aperture direction, for optical purposes. -/
def width : DSL.Launch K :=
  ![0, 0, f.μ⁻¹]

def jac (a : Coord K) : Mat4 K :=
  basis4 (fun j => difZ (f.chart i) a (Pi.single j 1,0)) (f.tangent i a)

/-- Column in screen coordinates. (No positive normalization of
momentum needed for the coordinate formula.) -/
def column (l : DSL.Launch K) (t : K) : Vec2 K :=
  Round.coords f.S f.g (f.arc i l t) (difZ (f.chart i) (l,t) (f.width,0))

/-- Its radial scale. -/
def scale : K := f.S / (K.sqrt 3 * f.μ)

/-- Optics input. -/
structure Guidepost (dw : ℝ) (l : DSL.Launch K) : Prop where
  hol : Hol (goods (f.pendant i)) (disc (fee dw 607) l)
  first (v) : size v ≤ 1 →
    size (difZ (goods (f.pendant i)) l v) ≤ (f.d^s 601)⁻¹
  second (v) : size v ≤ 1 →
    size (iterZ 2 (goods (f.pendant i)) l v) ≤ (f.d^s 601)⁻¹
  third (v) : size v ≤ 1 →
    size (iterZ 3 (goods (f.pendant i)) l v) ≤ (f.d^s 601)⁻¹
  gain : (f.pendant i).gain (l 2) ∈ Icc 1.7 1.8
  cost : (f.pendant i).cost (l 2) ∈ Icc 0.41569 0.41570
  slope : difZ (f.pendant i).cost (l 2) 1 / f.μ ∈ Icc (-66) (-63)
  seed :
    let z := f.arc i l i.hinge
    Round.Seed f.S f.g (Round.rescale (Round.pace f.g z)⁻¹ z)

/-- Reference chart information. -/
structure Trajectory (l : DSL.Launch K) (t : K) : Prop where
  hol : HolAt (f.chart i) (l,t)
  jac : f.d^s 611 ≤ (f.jac i (l,t)).det
  deriv : difZ (f.chart i) (l,t) (0,1) = f.tangent i (l,t)
  first (v) : size v ≤ 1 →
    size (difZ (f.chart i) (l,t) v) ≤ (f.d^s 601)⁻¹
  second (v) : size v ≤ 1 →
    size (iterZ 2 (f.chart i) (l,t) v) ≤ (f.d^s 601)⁻¹
  time : |f.chart i (l,t) 0 - l 0| ≤ 10
  merid : ∀ᶠ a in nhdsZ (l,t),
    f.meridian (f.chart i a) = f.lineSpot i (a.1 2) a.2

  shot : sail f.g (f.arc i l i.hinge) (t-i.hinge) = f.arc i l t
  frame : Round.Frame f.S f.g (f.arc i l t)
  pitch : |Round.pitch 0 f.g (f.arc i l t) - 0.08| ≤ 1e-5
  corot : |Round.pitch f.S f.g (f.arc i l t) - 0.08| ≤ 1e-5
  pace : Round.T (f.tangent i (l,t)) = Round.pace f.g (f.ray (f.bend i (l 2)) t)

  pull (v) : (f.arc i l t).2 ⬝ᵥ difZ (f.chart i) (l,t) (v,0) =
    (f.pendant i).gain (l 2) * (v 0 + (f.pendant i).cost (l 2) * v 1)
  /-- Intended to estimate the torque through the screen oscillator law. -/
  rad : |f.column i l t 0 / f.scale - Round.sinh t| ≤ 1e-7
  ang : |f.column i l t 1 + 12.5 * K.cos t| ≤ 1e-7
  /-- Very small near the endpoints but crucially larger than the
  square of the radial scale. -/
  ang_sign : f.column i l t 1 ≤ -(f.m^1957)

/-! ## Outcome -/

/-- Geometry of the persistent arch. -/
structure Crafted (f : Forge K) (dw : ℝ) : Prop extends Primed f dw, Drawn f where
  velocity : f.d^s 610.2 ≤ f.core.2.2
  needle {k x t} : |x| ≤ f.breadth → t ∈ f.span → f.Needle k x t
  skew {k j x y t u} : |x| ≤ f.breadth → t ∈ f.span →
    |y| ≤ f.breadth → u ∈ f.span →
    size (f.lineSpot k x t - f.lineSpot j y u) ≤ f.d^s 623 →
    f.Skew k j x y t u
  /-- Inverse Lipschitz in a single copy. -/
  close {k x y t u} : |x| ≤ f.breadth → t ∈ f.span →
    |y| ≤ f.breadth → u ∈ f.span →
    |x-y| + |t-u| ≤ size (f.lineSpot k x t - f.lineSpot k y u) / f.d^s 614
  hook : f.Hook dw
  guide {k l} : |l 2| ≤ f.breadth → f.Guidepost k dw l
  lifts (k) : LiftsOn (goods (f.pendant k)) {l | |l 2| ≤ f.breadth}
  traj {k l t} : |l 2| ≤ f.breadth → t ∈ f.span → f.Trajectory k l t
  /-- Local in longitude only. -/
  close_chart {k a b} :
    |a.1 2| ≤ f.breadth → a.2 ∈ f.span →
    |b.1 2| ≤ f.breadth → b.2 ∈ f.span →
    |a.1 1 - b.1 1| ≤ 4 →
    size (a-b) ≤ size (f.chart k a - f.chart k b) / f.d^s 615
end

/-! ## Persistent renderer -/

end Forge

/-- Outputs needed on the real side. -/
structure Product (A : Type) where
  dial : Dial A
  hook : A → A
  pendant : Copy → Pendant A

def Product.blank (A : Type) [Zero A] : Product A :=
  ⟨0, 0, fun _ => ⟨0,0,0,0⟩⟩

instance : Nonempty (Product ℝ) := ⟨Product.blank _⟩

namespace Forge

variable [Zoom] (f : Forge K)

/-- Models for input. -/
structure Read (g : Hy (Forge ℝ)) : Prop where
  S : Reads f.S g.S
  metric : Models f.g g.g
  d : Reads f.d g.d
  m : Reads f.m g.m
  up : Reads f.up g.up
  down : Reads f.down g.down

/-- Models for output. -/
structure Made (a : Hy (Product ℝ)) : Prop where
  dial : Reads f.dial a.dial
  hook : ModelsOn f.hook a.hook (Icc 0.30 0.98)
  pendant (k) :
    ModelsOn (goods (f.pendant k)) (goods (a.pendant k)) {l | |l 2| ≤ f.breadth}

end Forge

/-- Renderer for persistent calculation. Takes an auxiliary small scale. -/
def Manufactures (p : Forge ℝ → ℝ → Product ℝ) : Prop :=
  ∀ [Zoom] {f : Forge K} {dw} {g : Hy (Forge ℝ)} {t : Hy ℝ},
    f.Crafted dw → f.Read g → Fine (Forge.fee dw 608) t → f.Made (p g t)

@[no_expose] def factory : Forge ℝ → ℝ → Product ℝ :=
  Classical.epsilon Manufactures

/-- Main contract for arch core. -/
class CoreTheory : Prop where
  draw :
    ∀ [Request] [Design] [Block] [Zoom] {f : Forge K} {dw},
    f.Primed dw → f.Drawn
  craft :
    ∀ [Request] [Design] [Block] [Zoom] {f : Forge K} {dw},
    f.Primed dw → f.Mirror → f.Crafted dw
  manufacturer :
    ∀ [Request] [Design] [Block], ∃ p, Manufactures p

theorem factory_makes [CoreTheory] : Manufactures factory :=
  Classical.epsilon_spec CoreTheory.manufacturer

namespace Forge.Primed
export CoreTheory (draw craft)
end Forge.Primed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
