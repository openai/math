module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Wave.Campaign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSkyCart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorWheel

/-!
# Into polar phase space

The canonical elementary chart `track` from a cylinder (and action `I`)
to spherical-polar variables, on intermediate retrograde inclinations.
Fast angle is zero at the positive equator crossing of the great circle;
the other angle is the longitude of that crossing. We also record the
composition with the **legacy lens**, the path from here to static
coordinates and the reading of a graph in this chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc G Harbor Set
open scoped FastInstances

/-- Cylinder slots and action. -/
abbrev Rolls (A : Type) := Cylinder A × A

variable [Zoom]

def span (c : K) : K := K.sqrt (1 - c^2)

/-- Cylinder to polar. The passive angle `v` is ignored. -/
def track (z : Rolls K) : TS K :=
  let x := z.1.1
  TS.dial x.t (x.ψ - x.θ) (span x.c * K.sin x.θ) (span x.c * K.cos x.θ)
    (-x.c * z.2) (3 + z.1.2.1) (z.2 * z.1.2.2)

def trackR (z : Rolls ℝ) : TS ℝ :=
  let x := z.1.1
  let a := Real.sqrt (1 - x.c^2)
  let U := a * Real.sin x.θ
  let V := a * Real.cos x.θ
  let Y := Real.sqrt (1 - U^2)
  TS.of x.t
    (x.ψ - x.θ + Real.arctan (U * V / (1 + x.c - U^2)))
    (3 + z.1.2.1) (Real.arctan (U/Y))
    (-x.c * z.2) (z.2 * z.1.2.2) (z.2 * V/Y)

/-- Partial inverse, passive angle zero, centered at `δ` for reading the fast angle. -/
def retrace (δ : K) (z : TS K) : Rolls K :=
  let θ := δ + K.arctan
    ((z.u * K.cos δ - z.v * K.sin δ)/(z.v * K.cos δ + z.u * K.sin δ))
  (((z.c,0,(θ,z.L+θ),z.1), z.2.1 1 - 3, z.2.2 1 / z.I), z.I)

namespace Wave

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable (a : Wave)

/-- Into polar coordinates at legacy time. -/
def train (z : Cylinder K) : TS K :=
  track ((z.1.atT (a.clock z.1),z.2),1)

def base (x : Label K) : TS K := a.train (x,0)

variable [Legacy]

/-- On through the lens, returning to plate time. -/
def polar (z : Cylinder K) : TS K :=
  (z.1.t,a.p.lens.x (a.train z),a.p.lens.mom (a.train z))

/-- On into Cartesian coordinates. -/
def point (z : Cylinder K) : Plate.Pt K := (a.polar z).cart

/-- Reference graph in cylinder variables. -/
def graph (H : Plate.Family K) : Graph :=
  fun z => H z.1.v (a.point z) - a.p.lens.sigma (a.train z)

end Wave

namespace Track

def belt : Set (Rolls K) :=
  {z | z.1.1.c ∈ Icc 0.08 0.26 ∧ Cart.size z.1.2 ≤ 1 ∧ z.2 ∈ Icc 0.1 10}

def seen : Set (TS K) :=
  {z | z.c ∈ Icc 0.08 0.26 ∧ |z.2.1 2| ≤ 1.52 ∧
    Cart.size (z.2.1 1 - 3, z.2.2 1 / z.I) ≤ 1 ∧ z.I ∈ Icc 0.1 10}

def aim (δ : K) (z : TS K) := z.v * K.cos δ + z.u * K.sin δ

def patch (δ : K) : Set (TS K) := {z ∈ seen | 0.4 < aim δ z}

structure Laws : Prop where
  models : ModelsOn track trackR belt
  lifts : LiftsOn track belt
  hol (z) : z ∈ belt → Hol track (disc 0 z)
  image : MapsTo track belt seen
  I (z) : z ∈ belt → (track z).I = z.2
  c (z) : z ∈ belt → (track z).c = z.1.1.c
  L (z) : z ∈ belt → (track z).L = z.1.1.ψ - z.1.1.θ
  sin (z) : z ∈ belt → (track z).u = span z.1.1.c * K.sin z.1.1.θ
  py (z) : z ∈ belt →
    (track z).2.2 2 = z.2 * (span z.1.1.c * K.cos z.1.1.θ) / K.cos ((track z).2.1 2)

  deck (x y : Label K) (n : NK) (i : K) : y.c = x.c → IntK ((y.θ-x.θ)/(2*K.pi)) →
    track ((y,n),i) = Lens.send (track ((x,n),i)) (y.t-x.t) (y.ψ-x.ψ-(y.θ-x.θ))
  fibers (z w) : z ∈ belt → w ∈ belt → track z = track w →
    z.2 = w.2 ∧ z.1.2 = w.1.2 ∧ z.1.1.c = w.1.1.c ∧ z.1.1.t = w.1.1.t ∧
    z.1.1.ψ - w.1.1.ψ = z.1.1.θ - w.1.1.θ ∧ IntK ((z.1.1.θ - w.1.1.θ)/(2*K.pi))

  contact (z h : Rolls K) : z ∈ belt →
    (track z).2.2 ⬝ᵥ (difZ track z h).2.1 =
      z.2 * (h.1.1.θ - z.1.1.c * h.1.1.ψ + z.1.2.2 * h.1.2.1)

  bound (z h) : z ∈ belt → Cart.size h ≤ 1 → Cart.size (difZ track z h) ≤ 1e10
  lip (z w) : z ∈ belt → w ∈ belt → Cart.size (track z-track w) ≤ 1e10 * Cart.size (z-w)
  jac (z w h) : z ∈ belt → w ∈ belt → Cart.size h ≤ 1 →
    Cart.size (difZ track z h - difZ track w h) ≤ 1e20 * Cart.size (z-w)

  aim_lifts (δ) : LiftsOn (aim δ) seen
  cover (z) : z ∈ seen → ∃ i : Fin 4, z ∈ patch ((i.val:K) * (K.pi/2))

  back (δ) : MapsTo (retrace δ) (patch δ) belt
  right (δ z) : z ∈ patch δ → ∀ w ∈ disc 0 z, track (retrace δ w) = w
  center (z) : z ∈ belt → z.1.1.v = 0 →
    track z ∈ patch z.1.1.θ ∧ retrace z.1.1.θ (track z) = z
  back_disc (δ z) : z ∈ patch δ → ∀ r, 0 ≤ r →
    MapsTo (retrace δ) (disc r z) (disc r (retrace δ z))
  back_lifts (δ) : LiftsOn (retrace δ) (patch δ)
  back_hol (δ z) : z ∈ patch δ → Hol (retrace δ) (disc 0 z)
  back_bound (δ z h) : z ∈ patch δ → Cart.size h ≤ 1 →
    Cart.size (difZ (retrace δ) z h) ≤ 1e20

end Track

end

class TrackTheory : Prop where
  laws [SmoothBranching.ADS.ZoomCalc.Zoom] : SmoothBranching.ADS.Ext.RSky.Track.Laws

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
