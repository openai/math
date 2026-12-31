module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Policy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSun

/-!
# Symmetry vocabulary for synthetic calls

For ADS `rell`, `rattach`. We can use time symmetry for all cases other
than the upper renewals, and the full toric symmetry for the cases
without P (also excluding upper renewals).

For the upper ones the shifts in question will be those in
`Era.strike`. These account for a needed extra symmetry in year zero
stage costs: even when the exterior field is not time invariant, we can
make a one-parameter family by time shifting it. The time shift varies
very quickly with the parameter (to cover a period). But we will still
have widths in that parameter. In later years we no longer need to make
the shift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Harbor Stage

/-- Cases used every year. -/
def Case.Regular (k : Case) : Prop := k.morning = false ∧ k ≠ .white

/-- Cases for toric symmetry. -/
def Case.round : Case → Bool
  | .dawn | .crisp | .slate | .white => true
  | _ => false

/-- A symmetry: increase parameter by `u`, advance time by `t`
and rotate by `z`. -/
def Case.kick [Zoom] (k : Case) (τ : K → K → Prop) (u t z : K) : Prop :=
  (k.upper → τ u t) ∧ (k.round = false → z = 0)

variable [Request] [Design] [Forecast] [Block] [Script]
variable [Bell] [AlmanacTables]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- A combined parameter and time shift giving a period. -/
def Era.strike (age : Fin 32) (u t : K) : Prop :=
  scenario.Time (if age = 0 then u / scenario.slow + t else t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
