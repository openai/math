module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Split
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank

/-!
# When walls cross the bridge

Geometry input for the crossing calculation.
We can work with either hemisphere at once, using absolute
vertical cosine (`zed`); absolute latitude, clamped up in the polar
region (`lat`); and scaled radius R.

Of interest especially are latitudes near the two selected splits,
where we specify directions of strict entry. Note the split naming:
split 1 for crossing on the positive-time arm of a wall; 2 for
crossing on the negative-time arm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

set_option genSizeOf false
set_option genInjectivity false

open Zinc Bridge
open Room (Pin)
open Room.Zones (ray)

/-- Comparing the heights. -/
class Podium [Grain] [Peaks] : Prop where
  defeat [Zoom] {z : K} : K.real (y1 Grain.p) - 3*p ≤ crownYK z →
    Peaks.mid.k |z| + p ≤ Peaks.wall.k |z|
  hush [Zoom] {z : K} : crownYK z ≤ 0.55 →
    Peaks.wall.k |z| ≤ ridgeK 0.24 (crownYK z) - 0.0001

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]

section
variable [Zoom] (h : Hall K)

def zed (x : K4) : K := |ray x 3|
def lat (x : K4) : K := crownYK (ray x 3)
def ridge (x : K4) : K := ridgeK 0.24 (lat x)

def white (x : K4) : Prop :=
  h.R x ∈ Set.Icc 0.109 0.221 ∧ 0.4 ≤ lat x

def groove (x : K4) : Prop :=
  lat x ∈ Set.Icc 0.565 0.571

abbrev dz (x u : K4) := difZ zed x u
abbrev dR (x u : K4) := difZ h.R x u

/-- Latitude component dominates. -/
def loud (x u : K4) : Prop :=
  p^30 ≤ |dz x u| ∧ |dR h x u| + Cart.size u ≤ 1000 * |dz x u|

/-- Like outward wall movements at the crossing. -/
def Wears (x u : K4) : Prop :=
  loud h x u ∧ dz x u < 0 ∧ dR h x u ≤ -0.20 * dz x u

/-- Near but not extremely near a split latitude,
movements through a contact are directed toward it. -/
def Chorus (q : Query) (x u : K4) : Prop :=
  loud h x u ∧ dR h x u / dz x u ≤ -0.21 ∧
    ∀ y, (y = K.real (y1 Grain.p) ∨ y = K.real (y2 Grain.p)) →
      |lat q.x.2 - y| ∈ Set.Icc (2*p) 0.0005 →
      0 < (y - lat q.x.2) * dz x u

/-- Confinement and crossing tests for bridge or mate exposures. -/
structure Quartet (c : Coupon) (X : Token) (q : Query) : Prop where
  near : |c.y.hall.R q.x.2 - ridge q.x.2| ≤ p^3
  sings : groove q.x.2 → ∀ y ∈ nudge c.y.hall q, ∀ u, Wears c.y.hall y.2 u →
    ∀ d, ∀ a ∈ heights, p^45 ≤ (reply c X q).slope d a y u
  choir : groove q.x.2 → 8 ≤ q.rank →
    X.role = .mate ∧
    (∀ u ∈ (reply c X q).test, Chorus c.y.hall q q.x.2 u) ∧
    (q.high → ∀ w, Step c X w → w.swing → ∀ t ∈ w.span,
      w.trace t ∈ nudge c.y.hall q → Chorus c.y.hall q (w.run t) (w.velocity t))

/-- Bridge and mate behavior in the region of walls. -/
structure Music (c : Coupon) : Prop where
  quartet {X : Token} {q : Query} : white c.y.hall q.x.2 → Due c q X →
    (X.role = .bridge ∨ X.role = .mate) → Quartet c X q
  deep (x : Pin) : white c.y.hall x.2 → lat x.2 ≤ 0.55 →
    c.y.hall.R x.2 ≤ ridge x.2 - 0.0001 →
    (∀ d w, ∃ X : Token, X.role = .bridge ∧ X.Valid ∧ 19 ≤ value c X d w x) ∧
    ∀ q, Anchor c q → 6 ≤ q.rank → x ∉ nudge c.y.hall q

end

class Scorecard [Aperture] [Silo.Vista] [Bell] [Rider] : Prop where
  music [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Music e.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
