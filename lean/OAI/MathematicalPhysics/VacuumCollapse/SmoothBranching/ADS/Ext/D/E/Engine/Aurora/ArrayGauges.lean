module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Debut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesCrown
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Widths used for the day and crown scopes

With the beat at the day's width, we record that all three choices are
moderate for slot tests. The crowns use their own widths even during a
show (testing an inherited broader gauge). No minimum band fraction for
the show is needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Place G.Wx

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {j : Jar b} {s : Show j}

def Widths.windy (b : Book) : Widths :=
  ⟨slackFee b.yr, activeTime b.yr, activeTime b.yr, False⟩

theorem Widths.scope_cool (b : Book) : (Widths.cool b).scope b = G.Wx.cool b.yr := by
  have e : b.blank = extra b.yr := mul_one_div ..
  rw [Widths.cool, e]
  rfl

theorem Widths.scope_windy (b : Book) : (Widths.windy b).scope b = G.Wx.windy b.yr := rfl

namespace Show.Sound

private theorem selection (h : s.Sound) : s.x ∈ Set.Icc b.blank (0.2 * b.d) :=
  ⟨h.x.1, h.x.2.trans (by eprice [b.yr.pos])⟩

private theorem make (h : s.Sound) {w : Widths}
    (x : w.x ∈ Set.Icc b.blank (0.2 * b.d))
    (t : w.time ∈ Set.Icc b.blank (0.2 * b.d)) :
    w.Moderate b s.x ∧ b.blank ≤ w.x ∧ b.blank ≤ w.time :=
  ⟨⟨⟨le_trans (by eprice [b.yr.pos]) x.1, x.2⟩,
    ⟨le_trans (by eprice [b.yr.pos]) t.1, t.2⟩, selection h⟩, x.1, t.1⟩

theorem day_moderate (h : s.Sound) :
    s.widths.Moderate b s.x ∧ b.blank ≤ s.widths.x ∧ b.blank ≤ s.widths.time :=
  make h (selection h)
    ⟨le_trans (by eprice [b.yr.pos]) h.time.1, h.time.2.trans (by eprice [b.yr.pos])⟩

theorem cool_moderate (h : s.Sound) :
    (Widths.cool b).Moderate b s.x ∧ b.blank ≤ (Widths.cool b).x ∧
    b.blank ≤ (Widths.cool b).time := by
  apply make h
  · exact ⟨le_rfl, h.x.1.trans (selection h).2⟩
  · change 0.76 * Depth.W b.yr.x ∈ Set.Icc _ _
    constructor <;> eprice [b.yr.pos]

theorem windy_moderate (h : s.Sound) :
    (Widths.windy b).Moderate b s.x ∧ b.blank ≤ (Widths.windy b).x ∧
    b.blank ≤ (Widths.windy b).time := by
  apply make h <;> dsimp only [Widths.windy] <;> constructor <;> eprice [b.yr.pos]

end Show.Sound

theorem Show.ZoomPose.crowned {sc d} (pose : s.ZoomPose sc d) (a : b.Aperture)
    {u root} (crown : Crowned b.yr b.ann u root) (mem : sc ∈ u)
    (touch : ∃ t ∈ delta, b.Lit (d t).2.2) :
    sc = root := by
  obtain ⟨t, ht, lit⟩ := touch
  obtain ⟨v, _, _, probe, _, _, view⟩ := pose
  have trip : G.Wx.Trip b.ann sc v (fun t => (d t).2.2) :=
    ⟨_, probe, fun _ m => (view _ m).2.1⟩
  exact crown.trip mem trip ⟨t, ht, ((a.lit_iff _).mp lit).2.1⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
