module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Brokerage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.GalleryClear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastAwake

/-!
# Extra-weather upgrades in the actual years

In the licenses involving relay geometry the upgraded questions
about mixed years and about guests can both use this interface.
We're in the main lane, thus able to call on sharp clearance
for the relay geometry too. We check affordability of this
application of the treaty; it remains for the caller to check
tests on the new probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Desk Relay Warden

attribute [local instance] Scenario.calendar

local notation "t₀" => Toll.base current.slip.year

variable [Request] [Design] [Forecast] [Block]
variable [Press] [T.Disk.Engine]

/-- Relay lot used in ordinary annual portfolios. -/
abbrev lot [Zoom] (b : Brochure) (q : Survey) : Lot := ⟨q, false, all b q⟩

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]

/-! ## Budgeting for relay lots -/

namespace Bid
variable [Zoom] [Desk] [Compact] [Scenario]

variable {s : Stagebill} {q t} (h : Bid s q t) (hl : Scenario.lane = .main)
include h hl

theorem relaySector {a} (ha : a ∈ outer (all s.b q)) :
    sector s.b.hall.lane a = .relay :=
  sector_relay.mpr ⟨(mem_outer.mp ha).2, h.lane.trans hl⟩

theorem relay_cell {a} (ha : a ∈ outer (all s.b q)) : a ∈ Press.cells q.crop :=
  (mem_cells_relay (h.relaySector hl ha)).mp (mem_outer.mp ha).1

variable [Forecast.Ready]

theorem paid : (lot s.b q).Paid s t where
  cells _ ha := h.relay_cell hl ha
  roomy _ _ := h.roomy hl _

theorem single (ht : t = Toll.base s.b.slip.year) :
    (Order.single s (lot s.b q) t).OK Province.actual :=
  ⟨(h.relay hl).solo,
   { paid d := by cases d <;> exact h.paid hl
     solo _ := rfl
     pair h := Bool.noConfusion h
     rate := by subst t; exact ⟨le_rfl, .inl rfl⟩ }⟩

end Bid

variable [RSky.Lamp] [Cast] [NomNow] [NomNext]

section
variable [Zoom] [Desk] [Compact] [Scenario]
variable [Hand]

/-- Calls for the year in progress and for a light version of
the year ahead, at the cheaper rate. -/
def basket : Order := ⟨both, lot current .full, lot ahead .lite, t₀⟩

variable [Archive] [Now] [Draw] [TrayBed] [Next] [NextDraw]

theorem basket_ok [Forecast.Ready] (hl : Scenario.lane = .main) :
    basket.OK Province.actual :=
  ⟨NextDraw.joint hl,
   { paid d := by
       cases d
       · exact (today_bid .full).paid hl
       · exact lite_bid.paid hl
     solo h := Bool.noConfusion h
     pair _ :=
       ⟨rfl, ⟨fun h => (by cases h), fun h => by cases h⟩, fun h => by cases h⟩
     rate := ⟨le_rfl, .inl rfl⟩ }⟩

end

/-! ## Extra weather -/

variable [D.Geo.Widget] [Head]

structure Accepted [Zoom] [Desk] [Compact] [Scenario] [Hand] (P : Tabs.Weather (Fin 3)) :
    Prop where
  now : ClearYear current .full P t₀ (t₀).η
  ahead : ClearYear ahead .lite P t₀ (t₀).η
  guest : ClearG current.filmIssue P t₀ (t₀).η
  relay : basket.Aware P

class Remark [D.E.Size] [D.G.Office] : Prop where
  tour [Zoom] [Desk] [Compact] [Scenario] [Hand] {P} :
    Scenario.lane = .main → Accepted P → Tour current ahead P t₀

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
