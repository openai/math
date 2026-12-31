module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face

/-!
# Sweep panels in relay geometry

See ADS `rattach`. We distinguish three panels: two for the upper
exposures, one for the lower. They are swept using a depth coordinate
on a thin shoulder. The point of splitting the upper exposures is
to first solve with certain narrower shoulders left out. A panel also
corresponds to the zone in the atlas where we want an equation.

We store depth etc. *per ledger*, both in a zoom and as functions
of the raw inputs. Like `Atlas`, they are for one year, one snapshot.
This file is a cutset for the data terms; in particular these terms
can be used when rendering (recovering actual fields).

Sweep usage: the **current year's** atlas for the zone, but the
**last year's in the sweep** facet for the depth. That means: the
later of two years if doing a two-year sweep, the unique one if
doing a one-year sweep.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Room.Zones

/-- Panels:
* `wide` for the first sweep on top (omit some narrow shoulders),
* `upper` for the second sweep there,
* `lower` for sweeping in the lower zone.
-/
inductive Panel where
  | wide
  | upper
  | lower
deriving DecidableEq, Inhabited

namespace Panel

/-- Corresponding zone score; low inside. -/
def read {A : Type} : Panel → Atlas A → Loc A → A
  | wide => Atlas.wide
  | upper => Atlas.hi
  | lower => Atlas.lo

/-- Direction for the sweep. -/
def top : Panel → Bool
  | wide | upper => true
  | lower => false

end Panel

/-- Shoulder data, always defined, with a field indicating an
exposure patch. Through the patch in the desired zone,
`score` is the ratio `depth / retreat` and points in advance
of the shoulder have low score. -/
structure Facet (A : Type) extends Stencil A where
  depth : Loc A → A
  retreat : Loc A → A
  /-- High on exposure. -/
  eye : Loc A → A

/-- Builder for facet data and another zone score (`treat`;
for a renewal region, as before low inside). -/
class Facia [Request] [Design] [Forecast] where
  facetsRaw : Print → Ledger ℝ → Panel → Facet ℝ
  facetsK [Zoom] : Hy Print → Ledger K → Panel → Facet K
  treatRaw : Print → Ledger ℝ → Loc ℝ → ℝ
  treatK [Zoom] : Hy Print → Ledger K → Loc K → K

variable [Zoom]

/-- Representation. -/
structure Facet.Link (f : Facet K) (r : Hy (Facet ℝ)) : Prop where
  depth : Models f.depth r.depth
  retreat : Models f.retreat r.retreat
  score : Models f.score r.score
  normal : Models f.normal r.normal
  eye : Models f.eye r.eye

def Facet.exposure (f : Facet K) : Set (Loc K) :=
  {x | ¬ capped (f.eye x) 0.6}

/-! ## Slot-level construction

For constructions we may emit several slots, e.g. for different
copies of the arch. Here `Sleeve` for a slot supplies inputs both
for `Atlas` (most notably the through scores) and for `Facet`.
-/

/-- A glimpse of an exposure patch associated with one slot. -/
structure Glimpse (A : Type) where
  depth : Loc A → A
  retreat : Loc A → A
  eye : Loc A → A
  normal : Loc A → Loc A

/-- Blank when not contributing to the panel. -/
def Glimpse.blank {A : Type} [Zero A] [One A] : Glimpse A :=
  ⟨0,1,0,0⟩

/-- A sleeve, with scores associated to a slot. Boolean `true` on
the valuation for a variant used in constructing wider zones.
The apron is an auxiliary lower score, to select useful wings. -/
structure Sleeve (A : Type) where
  val : Bool → Loc A → A
  apron : Loc A → A
  panel : Panel → Glimpse A

/-- Representation of a glimpse. -/
structure Glimpse.Link (g : Glimpse K) (r : Hy (Glimpse ℝ)) : Prop where
  depth : Models g.depth r.depth
  retreat : Models g.retreat r.retreat
  eye : Models g.eye r.eye
  normal : Models g.normal r.normal

/-- Representation of a sleeve. -/
structure Sleeve.Link (s : Sleeve K) (r : Hy (Sleeve ℝ)) : Prop where
  val (w) : Models (s.val w) (r.val w)
  apron : Models s.apron r.apron
  panel (p) : (s.panel p).Link (r.panel p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
