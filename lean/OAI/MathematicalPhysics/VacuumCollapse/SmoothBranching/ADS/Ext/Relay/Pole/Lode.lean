module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Basis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens

/-!
# Kinetic core of the polar layer: firing a winding fan

Interface for the launch construction and control of rays
all the way through torque and separation.

We want a geodesic congruence, null and normal to the impact
direction at launch. In scaled coordinates:
* section `(t,x,y) = (t,z,j J Ω(z))`
  where `Ω(z)` is unit at angle `10^5 z`;
* shots continue along the chord of this heading to high precision;
* moreover in special launch zones there's an **exact** tying
  of velocity to depth contours supplied by the wall.
The fast winding is used for the polar startup elliptic problem.
It also gives the twist used for patch separation.

See ADS rgeo (polar layer and waist).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Set ZoomCalc.Cart DSL Geod
open scoped Matrix

/-! ## Fan and coordinates -/

section
variable {A : Type}

def fireLabel (b : V4 A) : Launch A :=
  ![b 0, b 1, b 2]

def withLast (l : Launch A) (t : A) : V4 A :=
  ![l 0, l 1, l 2, t]

variable [Field A]

def wind : A := 10^5

def omega (o : Tools A) (z : A) : V2 A :=
  ![o.cos (wind * z), o.sin (wind * z)]

/-- Normalized label `(t, z, j)` → scaled launch point. -/
def foot (o : Tools A) (l : Launch A) : V4 A :=
  put (l 0) (l 1) (l 2 • J (omega o (l 1)))

namespace Bay
variable (B : Bay A)

/-- Physical position at launch, from normalized label. -/
def start (o : Tools A) (l : Launch A) := B.cart o (foot o l)

/-- Normalized label → actual launch label
`(t, s T, i) = (t, s (.116 + h z), p j)`. -/
def label (l : Launch A) : Launch A :=
  ![l 0, B.s * B.R (l 1), B.p * l 2]

def unit (o : Tools A) := B.p * o.rt 3

/-- From normalized coords (including chord length) to actual DSL
coordinates. -/
def param (o : Tools A) (b : V4 A) : Coord A :=
  (B.label (fireLabel b), B.unit o * b 3)

/-- Tile coordinate (from actual launch label). -/
def tile (l : Launch A) : A := l 1 / B.s

def normLabel (l : Launch A) : Launch A :=
  ![l 0, (B.tile l - rp) / B.h, l 2 / B.p]

def normCoord (o : Tools A) (c : Coord A) : V4 A :=
  withLast (B.normLabel c.1) (c.2 / B.unit o)

end Bay
end

section
variable [Zoom]

/-- Ideal chord in scaled coordinates. -/
def line (b : V4 K) :=
  let W := omega gloss (b 1)
  put (b 0) (b 1) (b 2 • J W + b 3 • W)

def pointing (b : V4 K) :=
  put 0 0 (omega gloss (b 1))

def pitch (i : K) : K := i / K.sqrt (1 + i^2)

/-- Leading approximation (scaled coordinates). -/
def Bay.orbit (B : Bay K) (b : V4 K) :=
  let W := omega gloss (b 1)
  let i := B.p * b 2
  let v := B.p * b 3
  let u := K.sqrt (1+i^2) * K.sin v / K.cos v
  let Rout := pitch i + (B.R (b 1) - pitch i) * Round.cosh v
  put (b 0 + K.sqrt 27 * v) ((Rout-rp)/B.h)
    (b 2 • J W + (u / B.p) • W)

/-- Big label box. -/
def field : Set (Launch K) := {l | |l 1| ≤ 0.95 ∧ |l 2| ≤ 2}

/-- Big chart box. -/
def cabin : Set (V4 K) := {b | fireLabel b ∈ field ∧ |b 3| ≤ 2}

/-- Payment label zone, where we might query the wall at launch. -/
def due (m : Bool) : Set (Launch K) :=
  {l | bitSign m * l 1 ≤ -0.21 ∧ |l 2| ∈ Icc 0.221 0.29}

/-- Inner label zone, where we need exact tangency. -/
def tie (m : Bool) : Set (Launch K) :=
  {l | bitSign m * l 1 ≤ -0.28 ∧ |l 2| ∈ Icc 0.225 0.275}

end

/-! ## Launch data

`Charge` is the nontrivial part of the guide and fringe. In particular
it sets the pitch of the restricted launch covector, normalized to
`dt + tilt dT`. Thus `tilt` selects the rays.
-/

structure Charge (A : Type) where
  lead : Launch A → V4 A
  tilt : Launch A → A
  focus : Launch A → A

structure Fan (A : Type) where
  bay : Bay A
  g : Background A
  charge : Charge A

namespace Fan
section
variable {A : Type} [Field A] (F : Fan A)

def guideAt (o : Tools A) : Guide A where
  g := F.g
  q l := F.bay.start o (F.bay.normLabel l)
  lead := F.charge.lead
  j l := ![1, F.charge.tilt l / F.bay.s, 0]

def fringe : Fringe A where
  tile := F.bay.tile
  base l := l 0
  tilt := F.charge.tilt
  focus := F.charge.focus
  bias _ := 0

/-- Fields for comparing the launch data, in normalized labels. -/
def table (l : Launch A) : V4 A × A × A :=
  let u := F.bay.label l
  (F.charge.lead u, F.charge.tilt u, F.charge.focus u)
end

def raw (F : Fan ℝ) := F.guideAt plain

variable [Zoom] (F : Fan K)

def guide := F.guideAt gloss

/-- Position in scaled coordinates. -/
def Z (b : V4 K) :=
  F.bay.cap gloss (F.guide.Z (F.bay.param gloss b))

/-- Velocity in scaled coordinates, w.r.t. normalized chord length. -/
def V (b : V4 K) :=
  difZ F.Z b ![0, 0, 0, 1]

/-- Additional phase-space output: momentum and velocity of the ray. -/
def extras (b : V4 K) :=
  let a := F.bay.param gloss b
  ((F.guide.ride a).2, F.guide.heading a)

end Fan

/-! ## Calibration -/

section
variable {A : Type} [Field A]

def axes : Mat2 A := !![1,0; 1,1]

def swap : Mat2 A := !![0,1; 1,0]

def matQ : Mat2 A := Chirp.q (swap * axes) 1

def matP : Mat2 A := Chirp.p (swap * axes) 1 1

end

section
variable [Zoom]

/-- Tile covector as transported by the fan. -/
def Fan.grad (F : Fan K) (c : Coord K) : V4 K :=
  ((F.guide.jac c)⁻¹)ᵀ *ᵥ
    (fun i => difZ F.fringe.tile c.1 (Wing.unit i).1)

/-- Calibration consequences for a lens shot using the fan. -/
structure Calibrated (p : K) (o : Lens.Shot K) (a : Coord K) : Prop where
  center {r : Stave.Gear} {h : ℝ} (valid : r.Valid) (hn : 0 ≤ h)
    (port : o.port ≤ 0.0000001) : o.Center h r a
  screen : Price 0 (o.screen 0 a)
  inv : Price 0 (o.screen 0 a)⁻¹
  derivative : Price 0 (difZ (o.screen 0) a (0,1))
  ratio : o.ratio a ∈ Icc 0.1 10
  charge : ExactPrice 0 (o.charge a)
  rate : ExactPrice 0 (o.rate a)
  rate_range : o.rate a ∈ Icc 1 (1/p)
  separation : ExactPrice 0 (o.separation a)

end

/-! ## Core control -/

section
variable [Zoom]

namespace Lode

/-- Bare physical units suffice for the ray engine here. -/
def unit : Scale := ⟨1,1⟩

/-- Calculational cost on input width `w`. -/
def cost (w : ℝ) : ℝ := 10000 * w

/-- Control of trajectories, footprints, and torque. Point `a`
is the actual ray coordinate corresponding to `b` in the big cabin.
`β` is the spin exponent. -/
structure Fires (F : Fan K) (β w : ℝ) (b : V4 K) (a : Coord K) : Prop where
  guide : F.guide.Ready (cost w) unit a
  fringe : F.fringe.Ready (cost w) F.guide a.1
  safe (u : ℝ) : 0 ≤ u →
    (∀ t ∈ Icc (0 : K) 1, Hol F.g (disc u (F.guide.Z (a.1, a.2*t)))) →
      Safe u unit F.g (F.guide.start a.1 (F.guide.j a.1)) a.2

  socket_b : ExactPrice 0 (F.guide.target a).b
  delta : ExactPrice 0 (F.guide.target a).delta
  jac : ExactPrice 0 (F.guide.jac a).det

  north : 0 < F.bay.orient (F.guide.Z a) 3
  hol : HolAt F.Z b
  orbit : Price β (F.Z b - F.bay.orbit b)
  orbit_le : size (F.Z b - F.bay.orbit b) ≤ F.bay.s / F.bay.p^100
  line : Error F.Z line b (1/10^18)
  direction : Error F.V pointing b (1/10^18)
  time : (F.guide.heading a) 0 * bitSign F.bay.south ∈ Icc 2 4
  extras : size (F.extras b) ≤ 100
  extras_dif : ∀ v, size v ≤ 1 → size (difZ F.extras b v) ≤ 1 / F.bay.p^100

  grad : ExactPrice (-2*β) (Geod.bil (F.g (F.guide.Z a))⁻¹ (F.grad a) (F.grad a))
  calibrated (o : Lens.Shot K) :
    Geod.Token (cost w) o F.guide F.fringe a →
    o.q a.1 = matQ → o.p a.1 = matP → Calibrated F.bay.p o a

structure Good (F : Fan K) (c : Conduit K) (β w : ℝ) : Prop where
  fires {b} : b ∈ cabin → Fires F β w b (F.bay.param gloss b)
  tangent {l m} : l ∈ field → l ∈ tie m →
    c.F m (foot gloss l) ⬝ᵥ F.V (withLast l 0) = 0

end Lode
end

/-! ## Interface

Further provisions below for varying backgrounds and widths delimit the
launch construction's nonlocality.
-/

/-- Input in one cap. -/
structure Shell (A : Type) where
  bay : Bay A
  g : Background A
  wall : Conduit A

/-- The polar launch operation. -/
structure Firebox where
  raw : ℝ → Shell ℝ → Charge ℝ
  zoom [Zoom] : Shell K → Charge K

section
variable [Zoom]

def Firebox.fan (L : Firebox) (s : Shell K) : Fan K := ⟨s.bay, s.g, L.zoom s⟩

structure Shell.Link (s : Shell K) (r : Hy (Shell ℝ)) : Prop where
  bay : s.bay.Link r.bay
  g : ZoomCalc.Models s.g r.g
  wall : s.wall.Link r.wall

structure Charge.Link (d : Charge K) (r : Hy (Charge ℝ)) : Prop where
  lead : ZoomCalc.Models d.lead r.lead
  tilt : ZoomCalc.Models d.tilt r.tilt
  focus : ZoomCalc.Models d.focus r.focus

namespace Lode

/-- Size regime. -/
structure Temper (B : Bay K) (β : ℝ) : Prop extends Bay.Positive B where
  ee : B.e^2 = B.p
  tiny : B.e ≤ 1 / 10^100
  small : B.s ≤ B.p^100
  beta : 0 ≤ β
  grain : ExactPrice 0 B.p
  cost : ExactPrice β B.s

/-- Input assumptions for a single fan (with base cost `w`). -/
structure Ready (s : Shell K) (m E : K) (β w : ℝ) : Prop where
  temper : Temper s.bay β
  profile : Round.Profile m s.bay.s E s.g
  wall : s.wall.Good s.bay
  base : β ≤ w
  metric : UniformZ w s.g
  wide {b} : b ∈ trench → ∀ i, Hol (s.wall.F i) (disc w b)

/-- Family with common cap parameters. -/
structure Display where
  bay : Bay K
  g : K → Background K
  wall : K → Conduit K

def Display.shell (D : Display) (v : K) : Shell K := ⟨D.bay, D.g v, D.wall v⟩

def Display.normal (D : Display) (i : Bool) (x : K × V4 K) :=
  (D.wall x.1).F i x.2

structure Joint (D : Display) (m E : K) (β w : ℝ) : Prop where
  ready (v) : Ready (D.shell v) m E β w
  metric : UniformZ w (Function.uncurry D.g)
  lifts (i) : LiftsOn (D.normal i) {x | x.2 ∈ trench}
  wide {b} : b ∈ trench → ∀ i v, Hol (D.normal i) (disc w (v,b))

structure Dry (f : K → Charge K) (w : ℝ) : Prop where
  lead : UniformZ (cost w) (fun x : K × Launch K => (f x.1).lead x.2)
  tilt : UniformZ (cost w) (fun x : K × Launch K => (f x.1).tilt x.2)
  focus : UniformZ (cost w) (fun x : K × Launch K => (f x.1).focus x.2)
  price (v l) : Price (- cost w / 2) ((f v).lead l, (f v).tilt l, (f v).focus l)

/-- Local fee `u` available on actual inputs consulted at launch.
Applied at normalized label `l`. -/
structure Damp (D : Display) (v : K) (l : Launch K) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  metric : Hol (Function.uncurry D.g) (disc u (v,D.bay.start gloss l))
  wall {i} : l ∈ due i → Hol (D.normal i) (disc u (v,foot gloss l))

/-- Agreement of actual inputs consulted at launch, up to time shift. -/
structure Same (s s' : Shell K) (l : Launch K) (dt : K) : Prop where
  metric : ∀ᶠ x in nhdsZ (s.bay.start gloss l),
    s'.g (x + ![bitSign s.bay.south * dt, 0,0,0]) = s.g x
  wall {i} : l ∈ due i → ∀ᶠ b in nhdsZ (foot gloss l),
    s'.wall.F i (b + ![dt,0,0,0]) = s.wall.F i b

/-- Secular difference assumptions (much stronger than sensitivity
to input label changes). -/
structure Changed (s s' : Shell K) (d : K) : Prop where
  nonneg : 0 ≤ d
  small : d ≤ s.bay.s^5
  metric : Round.jetClose s.g s'.g (s.bay.s^2 * d)
  wall (i) {b} : b ∈ trench →
    size (s.wall.F i b - s'.wall.F i b) ≤ s.bay.s^2 * d

/-- Resulting control of ray and velocity. -/
structure Drift (F G : Fan K) (b : V4 K) (d : K) : Prop where
  pos : size (F.Z b - G.Z b) ≤ d
  vel : size (F.V b - G.V b) ≤ d
  extras : size (F.extras b - G.extras b) ≤ d

/-- Core launch guarantees at fixed cap scales. -/
structure Firing (L : Firebox) (p m E : K) (β : ℝ) : Prop where
  good {s w} : Ready s m E β w → s.bay.p = p → Good (L.fan s) s.wall β w
  link {s w} {r : Hy (Shell ℝ)} {τ : Hy ℝ} :
    Ready s m E β w → s.bay.p = p → s.Link r → Fine (cost w) τ →
    (L.zoom s).Link (L.raw τ r)
  dry {D w} : Joint D m E β w → D.bay.p = p →
    Dry (fun v => L.zoom (D.shell v)) w
  damp {D w} : Joint D m E β w → D.bay.p = p → ∀ {l}, l ∈ field →
    ∀ {v u}, Damp D v l u →
    Hol (fun x : K × Launch K => (L.fan (D.shell x.1)).table x.2) (disc u (v,l))
  same {s s' w w'} : Ready s m E β w → s.bay.p = p →
    Ready s' m E β w' → s'.bay = s.bay →
    ∀ {l}, l ∈ field → ∀ {dt}, Same s s' l dt →
    ∀ᶠ a in nhdsZ l, (L.fan s').table (a + ![dt,0,0]) = (L.fan s).table a
  drift {s s' w w'} : Ready s m E β w → s.bay.p = p →
    Ready s' m E β w' → s'.bay = s.bay →
    ∀ {d}, Changed s s' d →
    ∀ {b}, b ∈ cabin → Drift (L.fan s) (L.fan s') b d

end Lode
end

/-- Kinetic core of the polar layer.
Thresholds: small positive real grain, then small round parameter. -/
class Lode where
  box : Firebox
  small :
    ∃ r : ℝ, 0 < r ∧
    ∀ p : ℝ, 0 < p → p ≤ r →
    ∃ d : ℝ, 0 < d ∧
    ∀ [Zoom] {m : K}, m ≤ K.real d →
      ∀ E β, Lode.Firing box (K.real p) m E β

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
