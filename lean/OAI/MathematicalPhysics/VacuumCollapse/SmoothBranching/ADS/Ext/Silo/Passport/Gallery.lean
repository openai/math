module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportItinerary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

/-!
# Geometry checks involving the guest

The transition packet is admitted between the two years. Here are
the full licenses for including it, and the year's credentials to
apply its construction. For the year ahead we're licensing its
transition too, as far as possible without a third year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc D.G D.Geo

variable [Request] [Design] [Forecast]

section
variable [Zoom]

/-- Motion criterion. Short even for the tiny lip units of this year.
The guest naturally lives on the scale of a next year (width W of
the next dial). Even in those units short, and ascending in depth
on the shallow end. -/
structure Step (i : Issue) (x y : K4) : Prop where
  root : |i.h.level x| ≤ 10 * i.d.W
  child : |i.h.level y| ≤ 10 * i.d.W
  shallow : i.h.level y ≤ 0.19e-6 * i.d.W → i.h.level x ≤ i.h.level y
  admit (r) : i.y.dial.Admit i.ann r x ↔ i.y.dial.Admit i.ann r y
  wisp : Wisp i.ann i.y.dial y x

end

variable [Block] [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables]

open Stage

variable [Script] [Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]
variable [RSky.Lamp] [Cast] [D.E.Size] [Office]

/-- Year with transition. -/
structure Exhibit [Zoom] (b : Brochure) : Prop where
  credible : b.filmIssue.Credible
  step {x y} : Office.move b.filmIssue x y → Step b.filmIssue x y
  welcome :
    let t := Toll.base b.slip.year
    Welcome (broad t) t b.filmIssue (folio b .full) (all b .full)

class Gallery [NomNow] : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Exhibit current

class NextGallery [NomNow] [NomNext] : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Exhibit ahead
  earlier [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    let t := Toll.base current.slip.year
    Earlier (broad t) t current.filmIssue (folio ahead .lite) (all ahead .lite)

/-! ## For upgrading the weather in a two-year call -/

structure Tour [Zoom] (y z : Brochure) (P : Tabs.Weather (Fin 3)) (t : Toll) : Prop where
  now : (folio y .full).Valid P t (all y .full)
  ahead : (folio z .lite).Valid P t (all z .lite)
  after : (folio y .full).After P t (all y .full) (folio z .lite) (all z .lite)
  welcome : Welcome P t y.filmIssue (folio y .full) (all y .full)
  earlier : Earlier P t y.filmIssue (folio z .lite) (all z .lite)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
