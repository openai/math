module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.FavorPlan

/-!
# Chart positions and tests

Consider movements on the wall, and elementary contact tests.

A movement can start at, or already away from, the hoisted launch.
We always move *outward*. The endpoint of particular interest
is the one *after* the movement.

A contact test uses the exact velocity at its position. Even though
a wall has an age and parameters, the test may use either day
in an ensemble. We allow the velocity of a movement, as well
as tiny perturbations: these help us find strictly inward vectors at
a corner of the acquisition region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

open Zinc Silo
open Room (Pin)
open Set

set_option genSizeOf false
set_option genInjectivity false

/-- Token of a copy. -/
def Copy.token (w : Copy) : Token := ⟨.wall, w.slot⟩

namespace Roads

/-! ## Measures -/

variable [Zoom] [Grain]

/-- The smaller of the two aperture depths. -/
def depth (w : Copy) (a : K) :=
  min (a - low p w) (high p w - a)

/-- Opening of the sheet. Use mainly `1.15` for the time cutoff. -/
def Clear (w : Copy) (d m : K) (z : Param K) : Prop :=
  d ≤ depth w (z.1 1) ∧ |z.2| ≤ m

/-- Direction allowed on a walk (rate of the time parameter). -/
def Out (w : Copy) (δ : K) (z : Param K) (r : K) : Prop :=
  |r| ∈ Icc 0.001 12 ∧ -δ ≤ r * (z.2 - hoist p w (z.1 1))

variable [Request] [Design] [Forecast] [Block] [Factory]

abbrev width (b : Brochure) : K := b.slip.width.wide

/-- Tolerance near launch. -/
def leanRoom (b : Brochure) : K := b.hall.d ^ s 269

/-! ## Position in a chart -/

abbrev Place (b : Brochure) (w : Copy) (e : Bool) (z : Param K) (x : Pin) :=
  Factory.studio.place b w e x.1 z = x.2

def flying (b : Brochure) (w : Copy) (x : Pin) : Prop :=
  ∃ e z, Clear w (42 * width b) 1.15 z ∧ Place b w e z x

/-- Map a parameter velocity. -/
abbrev vec (b : Brochure) (w : Copy) (e : Bool) (v : K) (z h : Param K) :=
  difZ (Factory.studio.place b w e v) z h

/-- Test vector at a point, in a given chart. There's some freedom
in parameter space near a movement velocity. -/
def Try (b : Brochure) (w : Copy) (x : Pin) (τ : K4) : Prop :=
  ∃ e z, Clear w (-p^5) 1.15 z ∧ Place b w e z x ∧
    ∃ r, Out w (leanRoom b) z r ∧
      ∃ h : Param K, Cart.size (h - (0,r)) ≤ p^100 ∧ vec b w e x.1 z h = τ

/-- Allowed vectors. -/
def test (c : Coupon) (w : Copy) (x : Pin) : Set K4 :=
  { τ | ∃ d, Try (c.day d) w x τ }

/-! ## Movements -/

/-- Simple chart trajectory. -/
structure Track where
  south : Bool
  label : Vec K
  start : K
  rate : K

def Track.z (r : Track) (t : K) : Param K := (r.label, r.start + t*r.rate)

/-- Description of a walk in its chart along the relevant span. -/
structure Journey (b : Brochure) (w : Copy) (k : Walk) (r : Track) : Prop where
  clear {t} : t ∈ k.span →
    Clear w ((if k.swing then 42 else 38) * width b) 1.15 (r.z t)
  place {t} : t ∈ k.span → Place b w r.south (r.z t) (k.trace t)
  out {t} : t ∈ k.span → Out w (leanRoom b) (r.z t) r.rate
  lifts : LiftsOn k.run k.span
  hol {t} : t ∈ k.span → HolAt k.run t
  velocity {t} : t ∈ k.span →
    k.velocity t = vec b w r.south k.v (r.z t) (0,r.rate)

def travels (c : Coupon) (w : Copy) (k : Walk) : Prop :=
  ∃ r, Journey (c.day k.day) w k r

end Roads

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
