module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Terrain

/-!
# Local motion in exposed sleeves

Low interface for estimating effective operators on rapidly moving pencil
apertures (companion MS: "Rates of the effective operators" and the
applications in "Stationary preparation and matching across the polar
caps" and "Renewal at the exposed edges and attachment to the exterior").

We use paths in phase/affine parameter space at once. The primitive
geometric estimates are phrased as a `Ticket` (local to **one point** in a
ruling chart). This allows a four-way separation:

* Making motions of the underlying geodesic/optical data through **one**
  ruling chart (at given nominal-input regularity).
* Deciding the terrain: which chamber of consistent pricing, how sharp
  the ordinary probes are (`Grid`), which depth difference (of which
  Year) demands protection in each sleeve.
* Ancestry and contact: where the chamber must continue to hold as we
  move along rulings; which depths they could graze and which they must
  pass through transversally.
* Analytic transport: even if the depth needing protection is that of
  a second ruling.

In particular, a motion argument can use the **same** Ticket criterion
at the base of an integral operator and at a guard along its ruling. It's
important that the criterion here costs no fee at all along a ruling.
Touching another exposure midway through the transport need not degrade
this criterion. The maneuver to *also* preserve the second depth, when
it matters, comes later, in analytic transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

open DSL Room

/-- Ordinary small-motion regime around an event (with spectator). -/
structure Grid where
  T : ℝ
  near : Pin → Pin → Prop

def Grid.pace (F : Zones.Frame) : Grid where
  T := F.T
  near := F.pace

def Grid.wind (F : Zones.Frame) (b : Zones.Breeze) : Grid where
  T := max F.T b.J
  near := b.wind F

/-- Spectator and launch label. -/
abbrev Tag := K × Launch K

/-- Spectator and chart point (in affine, *not* slope, coordinates). -/
abbrev Step := K × Coord K

def tag (e : Step) : Tag := (e.1, e.2.1)

/-- The actor's choice of how tightly to follow launch data through the
aperture. Can include a relative depth difference and is not assumed to
have any regularity. It is crucial however that this relation does not
see the last coordinate. -/
abbrev Skid := Tag → Tag → Prop

abbrev Path := K → Step

def reaches (g : Grid) (p : Skid) (e e' : Step) : Prop :=
  p (tag e) (tag e') ∧ High g.T (e'.2.2 - e.2.2)

def cloud (g : Grid) (p : Skid) (e : Step) : Set Step :=
  {e' | reaches g p e e'}

abbrev Charts := K → Chart K

def glow (c : Charts) (e : Step) : K :=
  (c e.1).light e.2

def pin (c : Charts) (e : Step) : Pin :=
  (e.1, (c e.1).pos e.2)

open Set

/-- The chart respects analytic motion in both directions
between the indicated affine cloud and the allowed positions `q`.

Only needed at chart points active for some marker. The spatial criterion `q` is typically
the grid neighborhood or its intersection with a condition on relative
depth difference, in either case furnished by the user. -/
structure Ticket (g : Grid) (p : Skid) (c : Charts) (e : Step) (q : Set Pin) : Prop where
  rides : MapsTo (pin c) (cloud g p e) q
  arc : Hol (pin c) (cloud g p e)
  pull {a t} : Arc a → t ∈ delta → a t = pin c e → MapsTo a delta q →
    ∃ b : Path, Arc b ∧ b t = e ∧
      (∀ i ∈ delta, pin c (b i) = a i) ∧
      ∀ i ∈ delta, ∀ j ∈ delta, reaches g p (b i) (b j)

/-- Predicate available on path arcs through the cloud. These need not
be anchored at the given point. -/
def rides (g : Grid) (p : Skid) (e : Step) (h : Path → Prop) : Prop :=
  ∀ b, Arc b → MapsTo b delta (cloud g p e) → h b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Heel
