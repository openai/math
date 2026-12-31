module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderTicket

/-!
# Shoulders of a sweep

See ADS `rattach`. Assign to each panel of a sweep, using one or
two years and two ledgers:

* the zone read from the first atlas,
* the depths and probes using the last year of the sweep,
* the durations, motions and earnings from the `Wage` scale table.

This only constructs the data; later we prove the shoulder
conditions when the wave construction and calendars are in place.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Panel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Silo Room Room.Zones

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Price for spatial motion. -/
def rate (dw : ℝ) (y z : Slip) : Panel → ℝ
  | wide => Wage.wide dw
  | upper => Wage.upper dw z
  | lower => Wage.lower dw y

/-- Price for radial paths, including the coordinate cost. -/
def length (dw : ℝ) (y : Slip) : Panel → ℝ
  | wide => Wage.wideLen dw y
  | upper => Wage.upperLen dw y
  | lower => Wage.lowerLen dw y

/-- Score for belonging to the zone (not the sweep depth). -/
def value [Loom] (P : Panel) (y : Brochure) (x : Pin) : K :=
  P.read (Loom.atlasK y.print (y.ledger x.1)) x.2

/-- Facet, at a spectator value. -/
def data [Facia] (P : Panel) (z : Brochure) (v : K) : Facet K :=
  Facia.facetsK z.print (z.ledger v) P

def pouch (P : Panel) (p : ℝ) : Set (Loc K) :=
  {x | capped |radius x - 3| 0.28 ∧
    (P = .lower → capped ((1 - (ray x 3)^2) / (K.real p)^2) (0.60^2))}

/-- Neighborhood of the equator of the bridge. -/
def crown (h : Hall K) : Set (Loc K) :=
  let d := h.d ^ s 270
  {x | capped (|ray x 3| / d) 1 ∧ capped (|h.R x - 0.24| / d) 1}

/-- Sweep shoulder. The breeze is allowed only for a two-year sweep. -/
def face [Loom] [Facia] (P : Panel) (p dw : ℝ) (μ : K) (windy : Bool)
    (y z : Brochure) : Face where
  frame := ⟨y.hall.s, P.rate dw y.slip z.slip⟩
  sp := Wage.sp dw
  width := Wage.Wx y.slip
  len := P.length dw y.slip
  upper := P.top
  zone a := {x | capped (P.value y x) a}
  pouch := {x | x.2 ∈ P.pouch p}
  exposure := {x | x.2 ∈ (P.data z x.1).exposure}
  depth x := (P.data z x.1).depth x.2
  retreat x := (P.data z x.1).retreat x.2
  score x := (P.data z x.1).score x.2
  normal x := (P.data z x.1).normal x.2
  breeze := ⟨Wage.palm dw y.slip, μ⟩
  roost := {x | P = .wide ∧ windy ∧ x.2 ∈ crown y.hall}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Panel
