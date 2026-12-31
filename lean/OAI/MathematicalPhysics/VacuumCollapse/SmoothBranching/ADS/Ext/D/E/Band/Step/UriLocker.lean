module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.UriEntry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Mooring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Harbor

/-!
# Through the chokes

ADS `dann`, F.D9. Exit from the steering loop.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Microwave T.Glide Campaign
variable [Request] [Design] [Forecast] [E.Size] [Socket]

section
variable [Zoom]
variable {b : Book} (z : Slip) (o : Office b) (Y₀ : Page b)

structure Exit (Y : Page b) : Prop where
  valid : Valid o z Y₀ (Age.dawn (Rung.steps b.page + 1)) Y
  moving : OnBeat b Y
  real : Whole b Y
  early : Saved o Y₀ Y (9.62 * z.year.P 2) (0.4 * b.dial.Odiam)
  late : Saved o Y₀ Y (9.62 * z.year.P 1) (tip b)
  porch : Ark.Porch z o (total Y)

end

class Theory [Charter] : Prop where
  tally [Zoom] (i : G.Issue) (z : Slip) (o : Office (volume i)) (s : Flame o.a)
    (bat : Bat i) (k : Page (volume i)) (Y F) (hs : Mooring i z o s bat k)
    (entry : Entry z o s (plate o k) Y F) :
    ∃ y, Exit z o (plate o k) y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
