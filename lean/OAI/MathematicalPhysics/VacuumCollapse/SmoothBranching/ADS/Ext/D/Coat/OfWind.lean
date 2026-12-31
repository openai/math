module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat.Silk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Setting

/-!
# Program array of a wind

These are the fields to carry across the scale change, as a coat, after
specializing the spectator (ADS handoff; see `Coat.Silk`). Only some
transactions on the non-lip L-layer are enabled for programming in
the clip; we have unconditional sparsity `Dress.sparse`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen.Print Rotate Stage Silo

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar

abbrev ofWind (w : Wind (Clip.cabinet true).studio) (v : K) : Silo.Coat K KC :=
  (Clip.cabinet true).ink (w.f v)

theorem ofWind_eq_zero {w : Wind (Clip.cabinet true).studio} {v}
    (h : w.f v = 0) : ofWind w v = 0 := by
  rw [ofWind, h]
  exact funext fun a => (Clip.cabinet true).ink_zero a

theorem Dress.sparse (w : Wind (Clip.cabinet true).studio) (v) :
    Sparse (Calendar.slip 1).year (ofWind w v) := by
  let r := (Clip.cabinet true).toRoster
  intro a l h
  funext e t
  by_cases hl : l < r.staff.lanes
  · let k : r.staff.Lane := ⟨l, hl⟩
    have hx : ¬ r.enabled a (r.staff.batch k) := by
      rintro ⟨_, _, rk, lip, not_solo, batch⟩
      exact h ⟨rk, Bool.eq_false_iff.mpr lip, k, rfl, not_solo, batch⟩
    exact Studio.Roster.ink_off _ hx e t
  · exact r.ink_out _ hl a e t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Coat
