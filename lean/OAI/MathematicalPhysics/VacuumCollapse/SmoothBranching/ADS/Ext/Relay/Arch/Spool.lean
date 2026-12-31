module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens

/-!
# Launches for the arch

We already have one very carefully designed arch per side of the equatorial
plane in a persistent metric, and now want rays in an actual metric and with
optical data. See ADS rgeo (arch, strip launches).

Recall the core geometry:

* three copies per side;
* labels l (turn clock, turn longitude, aperture label);
* affine t from the turn; the hinge is at a particular t;
* with hemisphere reversed by `AxK.rev`, time runs the other way; we do
  not reorient the rays.

Here we actually launch at the hinge; the parameter t keeps its calibration
but the 0 time need no longer be a turn. Call these the lines.
Then we give them a strip optical normalization. With this normalization
we use a new affine parameter from the hinge, which we call s. This is the
parameter that will be used in poses, and for launches of displaced patches.

This file describes the Launch API, `SpoolTheory`. The vocabulary for the
launches is also the interface. E.g., to use the real formulas one only
needs the core data from `Forge.factory`, some tiling parameters, a metric,
and a differentiation scale. For estimates one also uses the persistent
metric and the properties of its launches, but not, e.g., any optically
launched family's position chart or velocities assumed as input.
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

/-! ## Lines -/

/-- North / south action on coordinates (or components of a vector or
covector). False is north. -/
def sided {A : Type} [Neg A] (south : Bool) (x : Vec4 A) : Vec4 A :=
  if south then vec4 (-x 0) (x 1) (-x 2) (-x 3) else x

namespace Pendant

section
variable {A : Type} [Field A]

/-- Use the pendant on the desired side. -/
def side (p : Pendant A) (south : Bool) : Pendant A :=
  { p with q := fun l => sided south (p.q l)
           lead := fun l => sided south (p.lead l) }

end

/-- Raw line, using labels and affine time t. -/
def lineRaw (p : Pendant ℝ) (τ : ℝ) (i : Copy) (g : Background ℝ) (a : Coord ℝ) :=
  Raw.ride τ (p.guide g) (a.1,a.2-i.hinge)

end Pendant

variable [Request] [Design] [Block]

namespace Forge
variable [Zoom] (f : Forge K) (i : Copy) (south : Bool)

def pennant : Pendant K := (f.pendant i).side south

/-- Reference arc, choosing hemisphere. -/
def startLine (a : Coord K) : Phase K :=
  let z := f.arc i a.1 a.2
  (sided south z.1,sided south z.2)

variable (g : Background K)

/-- Line shot in g. -/
def fly (a : Coord K) : Phase K :=
  ((f.pennant i south).guide g).ride (a.1,a.2-i.hinge)

/-- Phase and velocity of a line. -/
def pass (a : Coord K) :=
  let z := f.fly i south g a
  (z,Geod.vel g z)

/-- Aperture size we will use. -/
def range : K := f.d ^ s 617.5

def runway : Set K :=
  Icc (f.dial.1.1 - 3*f.toe) (f.dial.1.2 + 3*f.toe)

def runs (a : Coord K) : Prop :=
  |a.1 2| ≤ f.range ∧ a.2 ∈ f.runway

end Forge

/-! ## Motion hypotheses -/

namespace Forge
variable [Zoom]

/-- As in Primed but with fixed constants, allowing the metric to vary.
E.g. we can then use the near and along statements of `Round.Service`. -/
def medium (f : Forge K) (C E : K) (g : Background K) : Prop :=
  Round.Profile f.m f.S E g ∧ Round.Service C f.m f.S E g

/-- Bundle assumptions to use on the persistent arch. -/
structure Strung (f : Forge K) (dw : ℝ) (C E : K) : Prop extends f.Crafted dw where
  rev : ∀ x ∈ Round.band, ReversibleAt f.g x
  one : 1 ≤ C
  fits : C * f.m ≤ 1
  base : f.medium C E f.g

/-- An allowed new metric. -/
structure Season (f : Forge K) (C E : K) (g : Background K) : Prop where
  medium : f.medium C E g
  near : Round.jetClose f.g g (f.d ^ s 649)
  width : ∃ u, UniformZ u g

/-- Two metrics departing little through the way from the hinge.
For this test we take componentwise error just on the first ray. -/
def Tracks (f : Forge K) (i : Copy) (south : Bool) (g g' : Background K) (a : Coord K)
    (e : K) : Prop :=
  ∀ t ∈ uIcc i.hinge a.2, ∀ j ≤ 1, ∀ v, size v ≤ 1 →
    size (iterZ j (g - g') (f.fly i south g (a.1,t)).1 v) ≤ e

end Forge

namespace Forge
variable [Zoom] (f : Forge K) (i : Copy) (south : Bool) (g : Background K)

/-- Jacobian of the line chart. -/
def spanJac (a : Coord K) : Mat4 K :=
  Matrix.of fun j k => (difZ (f.fly i south g) a (Wing.unit k)).1 j

/-- Static estimates on one line shot in g. -/
structure Flight (a : Coord K) : Prop where
  hol : HolAt (f.pass i south g) a
  ready : ∃ h w, ((f.pennant i south).guide g).Ready h w (a.1,a.2-i.hinge)
  launches : g = f.g → ∀ᶠ b in nhdsZ a, f.fly i south g b = f.startLine i south b
  time :
    (difZ (f.fly i south g) a (0,1)).1 = (f.pass i south g a).2
  det : f.d ^ s 611.5 ≤ |(f.spanJac i south g a).det|
  first : ∀ v, size v ≤ 1 → size (difZ (f.pass i south g) a v) ≤ (f.d^s 612)⁻¹
  second : ∀ v, size v ≤ 1 → size (iterZ 2 (f.pass i south g) a v) ≤ (f.d^s 612)⁻¹
  close : size (f.pass i south g a - f.pass i south f.g a) ≤ f.d^s 648
  close_diff : ∀ v, size v ≤ 1 →
    size (difZ (f.pass i south g) a v - difZ (f.pass i south f.g) a v) ≤ f.d^s 648
  radius : |srad (f.fly i south g a).1 - 3| ≤ 0.002
  time_vel : |(f.pass i south g a).2 0| ∈ Icc 5 5.3
  speed : size (f.pass i south g a).2 ≤ 11
  moment : size (f.fly i south g a).2 ≤ 11

end Forge

/-! ## Strip launches -/

/-- Tiling parameters as functions of the aperture label.

On active bands, α, β, slip are constant and the tile coordinate
and base phase are
`α * clock + β * longitude` and `-slip * longitude`
respectively. The restricted launch covector on the central
congruence is
`χ α (d(clock) + cost d(longitude))`.

We cut off the aperture label outside the range covered by the
core estimates; this makes it easier to arrange good global width
and rendering. A reserve factor lets us divide by `β - α * cost`
on active bands with no extension issues. -/
structure Band (A : Type) where
  α : A → A
  β : A → A
  slip : A → A
  χ : A → A
  cut : A → A
  reserve : A → A

namespace Band

variable {A : Type}

def values (w : Band A) (x : A) :=
  (w.α x,w.β x,w.slip x,w.χ x,w.cut x,w.reserve x)

section
variable [Zoom] (w : Band K) (f : Forge K)

/-- Tiling hypotheses, even on inactive bands. -/
structure Clean (dw : ℝ) : Prop where
  uniform : UniformZ (Forge.fee dw 626.4) w.values
  cut (x) : |w.cut x| ≤ f.range / 2
  α (x) : w.α x ∈ Icc 0.99 1.01
  χ (x) : w.χ x ∈ Icc 0.99 1.01
  reserve (x) : w.reserve x ∈ Icc (0.1*f.d^s 625) (10*f.d^s 625)

/-- Where optical estimates are required. -/
def Active (i : Copy) (dw : ℝ) (x : K) : Prop :=
  ∀ y ∈ disc (Forge.fee dw 626.5) x,
    w.cut y = y ∧ w.α y = w.α x ∧ w.β y = w.β x ∧ w.slip y = w.slip x ∧
    w.β y - w.α y * (f.pendant i).cost y = w.reserve y ∧
    w.χ y * w.reserve y = w.slip y

end

section
variable [Field A] (w : Band A)

/-- Clamp the aperture. -/
def narrow (l : Launch A) : Launch A := ![l 0,l 1,w.cut (l 2)]

/-- Normalization of the trajectory's momentum relative to core. -/
def stretch (p : Pendant A) (x : A) :=
  w.χ x * w.α x / p.gain x

/-- Convert coordinates `(l,s)` to the line chart. Used on active bands. -/
def align (p : Pendant A) (i : Copy) (a : Coord A) : Coord A :=
  (a.1,i.hinge + w.stretch p (a.1 2) * a.2)

def tile (l : Launch A) : A := w.α (l 2)*l 0 + w.β (l 2)*l 1

def base (l : Launch A) : A := -(w.slip (l 2)*l 1)

/-- Guide with the optical normalization but without clamping. -/
def painted (p : Pendant A) (g : Background A) : Guide A :=
  { p.guide g with
    j := fun l => (w.χ (l 2) * w.α (l 2)) • ![1,p.cost (l 2),0] }

/-- Final guide. -/
def guide (p : Pendant A) (g : Background A) : Guide A :=
  let d := w.painted p g
  { d with q := d.q ∘ w.narrow, lead := d.lead ∘ w.narrow, j := d.j ∘ w.narrow }

end
end Band

/-- A calibrated spool. -/
structure Spool (A : Type) where
  guide : Guide A
  fringe : Fringe A
  q : Launch A → Mat2 A
  p : Launch A → Mat2 A

/-- Scales for calibration. -/
structure ScaleData (A : Type) where
  μ : A
  Q : A
  P : A

def Forge.scaleData {A : Type} [Field A] (f : Forge A) : ScaleData A :=
  ⟨f.μ, f.d^s 614, f.d^s 613⟩

namespace Band

variable [Zoom] (w : Band K) (p : Pendant K) (g : Background K)

/-- Second screen label direction. In position, modulo the ray,
it gives dr plus a correction in the time direction. -/
def lever (l : Launch K) : Launch K :=
  let a := ((w.painted p g).jac (l,0))⁻¹ *ᵥ dr (p.q l)
  ![-(p.cost (l 2) * a 1),a 1,a 2]

/-- Squared length of one label direction along the central congruence. -/
def lengthSq (l : Launch K) (v : Launch K) (s : K) : K :=
  let a := w.painted p g
  let x := difZ a.Z (l,s) (v,0)
  Geod.bil (g (a.Z (l,s))) x x

/-- Tuning `focus` to cancel the derivative of squared length for that column.
Division by tv can be done even outside the active bands via `reserve`. -/
def setting (l : Launch K) : K :=
  let v := w.lever p g l
  let t := w.reserve (l 2) * v 1
  (difZ (w.lengthSq p g l v) 0 1 / 2 - difZ w.χ (l 2) (v 2) * t) / t^2

def fringe : Fringe K where
  tile := w.tile
  base := w.base
  tilt l := w.χ (l 2)
  focus := w.setting p g ∘ w.narrow
  bias := 0

/-- Matrix of chirp columns, using the two directions `Forge.width`
and `lever`. -/
def pair (k : ScaleData K) (l : Launch K) : Mat2 K :=
  tails ![0,0,k.μ⁻¹] (w.lever p g (w.narrow l))

def spool (k : ScaleData K) : Spool K where
  guide := w.guide p g
  fringe := w.fringe p g
  q l := Chirp.q (w.pair p g k l) k.Q
  p l := Chirp.p (w.pair p g k l) k.Q k.P

end Band

namespace Forge

variable [Zoom] (f : Forge K) (i : Copy) (south : Bool) (g : Background K) (w : Band K)

/-- Spool for the arch. -/
def spool : Spool K :=
  w.spool (f.pennant i south) g f.scaleData

def align : Coord K → Coord K :=
  w.align (f.pendant i) i

/-- Stretch for active label. -/
def stretch (x : K) := w.stretch (f.pendant i) x

/-- Testing region. -/
def usingAt (dw : ℝ) (a : Coord K) : Prop :=
  w.Active f i dw (a.1 2) ∧ (f.align i w a).2 ∈ f.runway

end Forge

namespace Spool
variable [Zoom] (b : Spool K)

/-- Spool fields depending on the actual metric, beyond the metric itself. -/
def dependent {A : Type} (b : Spool A) (l : Launch A) :=
  (b.fringe.focus l,b.q l,b.p l)

/-- Fields for rendering, other than metric. -/
def packet {A : Type} (b : Spool A) (l : Launch A) :=
  (b.guide.q l, b.guide.lead l, b.guide.j l,
   b.fringe.tile l, b.fringe.base l, b.fringe.tilt l, b.fringe.bias l, b.dependent l)

def grad (a : Coord K) :=
  ((b.guide.jac a)⁻¹)ᵀ *ᵥ (fun i => difZ b.fringe.tile a.1 (Wing.unit i).1)

def square (a : Coord K) :=
  Geod.bil (b.guide.g (b.guide.Z a))⁻¹ (b.grad a) (b.grad a)

end Spool

namespace Forge

open Lens Stave

variable [Zoom]

/-- Suggested port (used as upper bound). -/
def port {A : Type} [Field A] (f : Forge A) := f.d ^ s 627

/-- Lens conclusions. Note the width fee need not cover all the
year's dependence; these static optical conclusions are at low cost. -/
structure Optics (f : Forge K) (b : Spool K) (dw : ℝ) (a : Coord K) : Prop where
  square : f.d^s 627 ≤ b.square a
  calibrated {r : Gear} {h w : ℝ} {o : Shot K} :
    Token w o b.guide b.fringe a →
    b.q = o.q → b.p = o.p →
    fee dw 627 ≤ h → fee dw 627 ≤ r.η → fee dw 627 ≤ r.cost →
    o.port ≤ f.port →
    o.Center h r a ∧ f.d ^ s 627 ≤ o.separation a

variable (f : Forge K) (i : Copy) (south : Bool) (g : Background K) (w : Band K)

/-- Static estimates for a launched ray. -/
structure Tension (dw : ℝ) (a : Coord K) : Prop where
  optics : f.Optics (f.spool i south g w) dw a
  stretch : f.stretch i w (a.1 2) ∈ Icc 0.5 0.7
  ray :
    let b := f.spool i south g w
    let k := f.stretch i w (a.1 2)
    b.guide.ride a = Round.rescale k (f.fly i south g (f.align i w a)) ∧
    b.guide.heading a = k • (f.pass i south g (f.align i w a)).2
  close :
    let b := f.spool i south g w
    size (w.χ (a.1 2) • b.grad a - (b.guide.ride a).2) ≤ f.d ^ s 624
  det : f.d ^ s 612 ≤ |((f.spool i south g w).guide.jac a).det|

end Forge

/-! ## Width and locality -/

namespace Forge

variable [Zoom]

/-- Allowance: a lower bound on the final fee h if local metric fee u.
As elsewhere, fee zero is allowed. -/
def Room (dw u h : ℝ) : Prop :=
  0 ≤ u ∧ fee dw 627 ≤ h ∧ 10^24 * u ≤ h

/-- A family through spectator parameter v, assumed lifting globally;
geometry only needs width near the relevant line. -/
structure Cycle (f : Forge K) (C E : K) (G : K → Background K) : Prop where
  at_each (v) : f.Season C E (G v)
  width : ∃ u, UniformZ u (Function.uncurry G)

variable (f : Forge K) (i : Copy) (south : Bool) (G : K → Background K)

/-- Local holomorphy along a path, jointly with the spectator. -/
def Broad (u : ℝ) (v : K) (a : Coord K) : Prop :=
  ∀ t ∈ uIcc i.hinge a.2,
    Hol (Function.uncurry G) (disc u (v,(f.fly i south (G v) (a.1,t)).1))

/-- Fairness output on the line. -/
def flyWide (h : ℝ) (v : K) (a : Coord K) : Prop :=
  FairZ h (v,a) (fun p =>
    f.fly i south (G p.1) p.2 - ((f.fly i south (G v) a).1,0))

variable (w : Band K)

def bobbins (v : K) : Spool K :=
  f.spool i south (G v) w

end Forge

namespace Spool

variable [Zoom]

/-- Guide and fringe readiness including joint criteria at the label. -/
structure Ready (h : ℝ) (b : K → Spool K) (v : K) (a : Coord K) : Prop where
  guide : ∃ k, (b v).guide.Ready h k a
  fringe : (b v).fringe.Ready h (b v).guide a.1
  joint : Guide.Joint h (fun t => (b t).guide) v a
  fringeJoint : Fringe.Joint h (fun t => (b t).fringe) v a.1
  width : FairZ h (v,a.1) (fun p => (b p.1).dependent p.2)

/-- Fields globally wide. -/
def Wide (h : ℝ) (b : K → Spool K) : Prop :=
  UniformZ h (fun p : K × Launch K => (b p.1).packet p.2)

end Spool

/-! ## Label shifts

For a clock shift and longitude shift there is a motion on the launches:
in the north reference, translate time and rotate; compose on either
side with the hemisphere involution if called for.
-/

namespace Turnover

variable [Zoom]

def jump (t z : K) : Launch K := ![t,z,0]

def turn (south : Bool) : Mat4 K :=
  if south then revM else 1

def motion (south south' : Bool) (t z : K) : Motion where
  A := turn south' * rotM z * turn south
  c := sided south' (t • dt)

/-- Metric agreement in a germ under the motion. -/
def Echo (m : Motion) (g g' : Background K) (x : K4) : Prop :=
  ∀ᶠ y in nhdsZ x, g y = m.Aᵀ * g' (m.pos y) * m.A

end Turnover

/-! ## Rendering -/

namespace Forge
variable [Zoom]

/-- Reading a pendant from a raw one (without the hemisphere transform);
we can use the persistent renderer from Core. -/
def ReadsPendant (f : Forge K) (i : Copy) (p : Hy (Pendant ℝ)) : Prop :=
  ModelsOn (goods (f.pendant i)) (goods p) {l | |l 2| ≤ f.breadth}

end Forge

/-- A renderer to contribute the few spool fields needing rendering of
derivatives. -/
abbrev Finisher :=
  ℝ → Band ℝ → Pendant ℝ → Background ℝ → ScaleData ℝ →
    Launch ℝ → ℝ × Mat2 ℝ × Mat2 ℝ

namespace Finisher

def raw (r : Finisher) (τ : ℝ) (w : Band ℝ) (p : Pendant ℝ) (g : Background ℝ)
    (k : ScaleData ℝ) : Spool ℝ where
  guide := w.guide p g
  fringe := {
    tile := w.tile
    base := w.base
    tilt := fun l => w.χ (l 2)
    focus := fun l => (r τ w p g k l).1
    bias := 0
  }
  q l := (r τ w p g k l).2.1
  p l := (r τ w p g k l).2.2

structure ReadsScale [Zoom] (k : ScaleData K) (k' : Hy (ScaleData ℝ)) : Prop where
  μ : Reads k.μ k'.μ
  Q : Reads k.Q k'.Q
  P : Reads k.P k'.P

/-- A finisher gives the real fields needed on top of the core renderer. -/
def Completes (r : Finisher) : Prop :=
  ∀ [Zoom] {f : Forge K} {dw C E g w} {u h : ℝ},
    f.Strung dw C E → f.Season C E g → UniformZ u g →
    Forge.Room dw u h → Band.Clean w f dw →
    ∀ {τ : Hy ℝ} {i} {p : Hy (Pendant ℝ)} {w' : Hy (Band ℝ)}
      {g' : Hy (Background ℝ)} {k' : Hy (ScaleData ℝ)},
    Fine h τ → f.ReadsPendant i p → Models w.values w'.values →
    Models g g' → ReadsScale f.scaleData k' →
    ∀ south, Models
      (f.spool i south g w).packet
      (raw r τ w' (p.side south) g' k').packet

end Finisher

@[no_expose] def finisher : Finisher :=
  Classical.epsilon Finisher.Completes

/-! ## Interface -/

namespace Forge

open Turnover

/-- Services from a strung arch, at a given copy. -/
structure Usable [Zoom] (f : Forge K) (dw : ℝ) (C E : K) (i : Copy) (south : Bool) : Prop where

  /- Lines -/
  flight {g a} : f.Season C E g → f.runs a → f.Flight i south g a
  move {g g' a e} : f.Season C E g → f.Season C E g' →
    f.runs a → f.Tracks i south g g' a e →
    size (f.pass i south g a - f.pass i south g' a) ≤ e / (f.d ^ s 612)
  lifts {G} : f.Cycle C E G →
    LiftsOn (fun p : K × Coord K => f.fly i south (G p.1) p.2) {p | f.runs p.2}
  width {G u h v a} : f.Cycle C E G → Room dw u h → f.runs a →
    f.Broad i south G u v a →
    f.flyWide i south G h v a
  echo {south' g g' a t z} :
    f.Season C E g → f.Season C E g' → f.runs a →
    let m := motion south south' t z
    (∀ s ∈ uIcc i.hinge a.2, Echo m g g' (f.fly i south g (a.1,s)).1) →
    f.fly i south' g' (a+(jump t z,0)) = m.phase (f.fly i south g a)
  renders {u h g} {τ : Hy ℝ} {p : Hy (Pendant ℝ)} {g' : Hy (Background ℝ)} :
    f.Season C E g → UniformZ u g → Room dw u h →
    Fine h τ → f.ReadsPendant i p → Models g g' →
    ModelsOn (f.fly i south g) ((p.side south).lineRaw τ i g') {a | f.runs a}

  /- Optical data -/
  tension {g w a} : f.Season C E g → Band.Clean w f dw → f.usingAt i w dw a →
    f.Tension i south g w dw a
  tensionWide {G w u h v a} : f.Cycle C E G → Band.Clean w f dw →
    Room dw u h → f.usingAt i w dw a → f.Broad i south G u v (f.align i w a) →
    Spool.Ready h (f.bobbins i south G w) v a
  global {G w u h} : f.Cycle C E G → Band.Clean w f dw →
    Room dw u h → UniformZ u (Function.uncurry G) →
    Spool.Wide h (f.bobbins i south G w)
  localize {south' g g' w t z l} :
    f.Season C E g → f.Season C E g' → Band.Clean w f dw →
    w.Active f i dw (l 2) →
    Echo (motion south south' t z) g g' ((f.pennant i south).q l) →
    ∀ᶠ k in nhdsZ l,
      (f.spool i south' g' w).dependent (k + jump t z) =
      (f.spool i south g w).dependent k

end Forge

class SpoolTheory : Prop where
  usable :
    ∀ [Request] [Design] [Block] [Zoom] {f : Forge K} {dw C E},
    f.Strung dw C E → ∀ i south, f.Usable dw C E i south
  completes :
    ∀ [Request] [Design] [Block], ∃ r, Finisher.Completes r

theorem finisher_completes [SpoolTheory] : Finisher.Completes finisher :=
  Classical.epsilon_spec SpoolTheory.completes

namespace Forge.Strung
export SpoolTheory (usable)
end Forge.Strung

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
