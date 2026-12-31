module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignEraseLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage

/-!
# Movement rights at the entrance

Companion to `Lease`. In fetching a new occupant in an erasure comparison
one has to know that the region admits the right kinds of movement (besides
being wide enough for the ordinary waivers). This interface records that
geometry, for prepayment as well as for the idle seat. The duties here include
the special packets, not just the ordinary ones. For use in authenticating
the specific receipt a solver brings to an idle session.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Silo Stage T.Glide E.Place

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script] [Cast] [G.Head.Flute]

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall
local notation "i" => nowTicket.filmIssue

structure Ramp [Zoom] [Desk] [Desk.Compact] [Scenario] : Prop where
  solidGC {s U} : Here (a).ann (z).dial s U → ∀ e, ((i).skin e).Holds U
  space {U} : Spacious (a).ann z U → ∀ {b : Book}, b.yr = y → b.ann = (a).ann →
    b.PocketWide U ∧ Avg.Wide (2.15 * b.d) U
  steps {s U} : Here (a).ann (z).dial s U → ∀ {b : Book}, b.yr = y → b.ann = (a).ann →
    ∀ ⦃X Y⦄, X ∈ U → b.Step X Y → Y ∈ U
  blank {s U} : Here (a).ann (z).dial s U → s.allowsIdle → s.skip →
    ∀ X ∈ U, ¬(i).d.Admit (i).ann 590 X
  cold {k U} : Here (a).ann (z).dial (.band .wall k) U → U ⊆ (i).cold
  deep {k U} : Here (a).ann (z).dial (.band .wall k) U →
    ∀ {b : Book}, b.yr = y → b.ann = (a).ann →
      ∀ X ∈ U, ¬Price (2 * b.d) (b.ann.level X)
  weather : Scope.Weather (a).ann z

class Corridor : Prop where
  ramp [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Ramp

variable [Corridor]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
variable {U : Set K4} {s : Station} {k : Aisle}

namespace Here

theorem solidGC (h : Here (a).ann (z).dial s U) (e) : ((i).skin e).Holds U :=
  Corridor.ramp.solidGC h e

theorem space (h : Here (a).ann (z).dial s U)
    {b : Book} (hb : b.yr = y) (ha : b.ann = (a).ann) :
    b.PocketWide U ∧ Avg.Wide (2.15 * b.d) U :=
  Corridor.ramp.space (h.spacious Corridor.ramp.weather) hb ha

theorem steps (h : Here (a).ann (z).dial s U)
    {b : Book} (hb : b.yr = y) (ha : b.ann = (a).ann) :
    ∀ ⦃X Y⦄, X ∈ U → b.Step X Y → Y ∈ U :=
  Corridor.ramp.steps h hb ha

theorem blank (h : Here (a).ann (z).dial s U) (hi : s.allowsIdle) (hs : s.skip) :
    ∀ X ∈ U, ¬(i).d.Admit (i).ann 590 X :=
  Corridor.ramp.blank h hi hs

theorem cold (h : Here (a).ann (z).dial (.band .wall k) U) : U ⊆ (i).cold :=
  Corridor.ramp.cold h

theorem deep (h : Here (a).ann (z).dial (.band .wall k) U)
    {b : Book} (hb : b.yr = y) (ha : b.ann = (a).ann) :
    ∀ X ∈ U, ¬Price (2 * b.d) (b.ann.level X) :=
  Corridor.ramp.deep h hb ha

end Here

theorem Wedge.space (h : Wedge U) {b : Book} (hb : b.yr = y) (ha : b.ann = (a).ann) :
    b.PocketWide U ∧ Avg.Wide (2.15 * b.d) U :=
  Corridor.ramp.space h.spacious hb ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase
