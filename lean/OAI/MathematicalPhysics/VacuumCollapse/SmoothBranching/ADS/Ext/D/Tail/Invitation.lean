module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cravat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceWelcome
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Private

/-!
# Inviting a startup solution

At the start of the first stage, we take a preliminary metric,
plate, and coat fulfilling particularly strong requirements. The
solutions here come from very different constructions in main and
private games; with this invitation we can handle them together
as we improve depth. In the main game, at the end of processing,
we'll be able to retrace the exact input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [T.Glide.Early] [RSky.Lamp]

open Room

variable [Plate.Rules] [NomNow] [Banner]

class Invitation [Tender] : Prop where
  buyer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (y).age = 0 → Buyer Tender.g Tender.p Tender.f
  main [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Scenario.lane = .main → (y).age = 0 →
      Tender.g = Banner.g ∧ Tender.p = Banner.p ∧ Tender.f = Banner.f

@[expose] def entryCard [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (K → Cloth K) × (K → Plate K) × (K → Coat K KC) := by
  classical
  exact if Scenario.lane = .main then (Banner.g, Banner.p, Banner.f)
    else Classical.epsilon fun triple => Buyer triple.1 triple.2.1 triple.2.2

@[instance_reducible, expose] def makeTender : Tender where
  g := entryCard.1
  p := entryCard.2.1
  f := entryCard.2.2

attribute [local instance] makeTender in
theorem makeInvitation [Welcome] [T.Fill.Private] : Invitation where
  buyer hy := by
    change Buyer entryCard.1 entryCard.2.1 entryCard.2.2
    unfold entryCard; split
    · exact Welcome.buyer ‹_› hy
    · obtain ⟨g,p,f,h⟩ := T.Fill.Private.offer hy ‹_›
      exact Classical.epsilon_spec (p := fun t => Buyer t.1 t.2.1 t.2.2) ⟨(g,p,f),h⟩
  main h _ := by
    have h' : entryCard = _ := ite_eq_left h
    change entryCard.1 = _ ∧ entryCard.2.1 = _ ∧ entryCard.2.2 = _
    rw [h']; exact ⟨rfl,rfl,rfl⟩

theorem makeStarter [Tender] [Invitation] : Starter where
  buyer := Invitation.buyer

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Tail.makeTender
  SmoothBranching.ADS.Ext.D.Tail.makeInvitation
  SmoothBranching.ADS.Ext.D.Tail.makeStarter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
