module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.Panel.Chimes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize.DCapeTie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerQuery

/-!
# Scepter: comparison on the upper region

We compare two static effective systems for the same annual
geometry. Each may, or may not, include the guest. Each may even use
a different bed off the region, or a different program if it still
agrees in reach of the region.

This is useful when editing the L layer below (ADS dann). New bid:
at a low layer switch from plans without guest to plans including
the guest. To preserve earnings upstairs, the two beds must meet two
sets of eligibility criteria, but needn't ever meet *both*
simultaneously.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Cape

set_option autoImplicit false

@[expose] public section
noncomputable section

open Silo ZoomCalc

variable [Request] [Design] [Forecast] [Block]
variable [Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]

section

variable [Zoom]

abbrev active (t : Brochure) := cells t.hall.lane .full

/-- Single-ticket call on the actual plan. -/
abbrev annual (t : Brochure) (Λ : K) (guest : Bool) (ν : K → K)
    (coat : K → Coat K KC) (g : K → Cloth K) : Bundle where
  toCall := { Call.plain t.toTicket with guest := guest }
  l := fun v => t.ledger (ν v)
  l' := fun v => t.ledger (ν v)
  Λ := Λ
  coat := coat
  g := g

/-- A packet at one snapshot. -/
abbrev panel (t : Brochure) (v : K) (coat : Coat K KC) (i : Year.Cell) : Invoice.Panel :=
  ⟨t.slip.year, i, ⟨t.slip.leaflet, t.lobby .full v⟩, coat i⟩

structure Scepter (t : Brochure) : Prop where
  tie {Λ guest guest' ν ν' coat coat' g g'}
      (hν : ν = id ∨ ∃ v, ν = fun _ => v)
      (hν' : ν' = id ∨ ∃ v, ν' = fun _ => v)
      (h : (annual t Λ guest ν coat g).Ready false)
      (h' : (annual t Λ guest' ν' coat' g').Ready false)
      {b v v' : K} (lower : 40*t.slip.dial.a ≤ b)
      (upper : b ≤ 0.10*t.slip.dial.Ldiam)
      (hv : ν v = ν' v')
      (beds : ∀ x ∈ Scope.above t.hall.ann b, g v x = g' v' x)
      (ink : coat v = coat' v' ∨ ∀ i ∈ active t, Invoice.Panel.Chimes
        (Scope.above t.hall.ann b) (panel t (ν v) (coat v) i)
        (panel t (ν' v') (coat' v') i))
      {x} (hx : x ∈ Scope.above t.hall.ann b) :
    Prize.Tie (100*t.slip.year.P 31) x
      ((annual t Λ guest ν coat g).prize v) ((annual t Λ guest' ν' coat' g').prize v')

end

open Stage

variable [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [RSky.Lamp] [Cast]

class Start [NomNow] : Prop where
  scepter [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Scepter current

class Ahead [NomNext] : Prop where
  scepter [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Scepter ahead

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Cape
