module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert

/-!
# Common reel

An issue determines the choice of albums on all bands.
We expose this choice for sharing between constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

set_option autoImplicit false

open ZoomCalc Geo Head

variable [Request] [Design] [Forecast] [Zoom] [Camera]

local instance blank (p : Picture) : Nonempty p.Album :=
  ⟨⟨fun _ => ⟨0, 0, 0, false, false⟩, fun _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩⟩

/-- Choose albums on all bands. -/
def reel (i : Issue) : ∀ j, (i.concert.picture j).Album :=
  Classical.epsilon (Wx.Festival i.y i.concert)

theorem Credible.reel [Flute] [Calendar] {i : Issue} (h : i.Credible) :
    Wx.Festival i.y i.concert i.reel :=
  Classical.epsilon_spec (Calendar.launch _ _ h.ready rfl)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue
