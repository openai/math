module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Shed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# Round trip in the sunlit exterior

The upper clock winding condition puts any Main Round displacement
into the time lattice available in the Shed, even in late years
where only whole multiples of the long period are available. In
year zero this concerns simultaneous shifts in spectator and time;
the scenario has full early aperture then. Used by the Era echo
bookkeeping and in transferring sunlight itself.

See ADS `rell` (periods), `ttorus`, and `Silo.Tick`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Round

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Harbor Stage Desk Calendar

variable [Request] [Design] [Forecast] [Block] [Script] [Zoom] [Desk]
  [Compact] [Scenario] [Bell] [AlmanacTables] [Forecast.Ready]

attribute [local instance] Scenario.calendar

theorem strike {i : ℤ} {u t : K}
    (h : Round (slip i).time.inherited (slip i).time.slow u t)
    (hi : Run i) (hl : lane = .main) :
    scenario.Time (if (slip i).age = 0 then u / scenario.slow + t else t) := by
  have ps : 0 < Calendar.slow := tag_slow.pos
  have pp := K.pi_pos
  split
  case isTrue e =>
    have early := hi.early (by simp [e])
    have dw : scenario.dw = 1 := ite_eq_right early
    refine ⟨_, h.slow, .inr ⟨dw, ?_⟩⟩
    rw [year_slow hi, ite_eq_left ⟨hl, e⟩]
    change u / Calendar.slow + t = _ * (2*K.pi / Calendar.slow)
    field_simp
  case isFalse e =>
    refine ⟨_, h.fast.mul (Calendar.harbor hi hl e), .inl ?_⟩
    have pm : 0 < multiple := tag_multiple.pos
    have pi := (train hi).inherited_pos
    change t = _ * (multiple * (2*K.pi / Calendar.slow))
    field_simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Round
