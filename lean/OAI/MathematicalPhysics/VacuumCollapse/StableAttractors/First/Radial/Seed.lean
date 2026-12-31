module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Polar
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Implementation

-- internal

/-!
# Areal gauge for the spherical family

Additional interface for [V] C6. In this chart we have properties
of the metric and rays as far as (including) the second horizon.
See `Polar`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Seed

set_option autoImplicit false

/-- Polar representation. -/
def polar (s : Seed) : Polar := /-impl-/
  s.record.polar

variable (s : Seed)

theorem shape : s.polar.Shape s.reg := /-impl-/ by
  simpa only [polar, record_def] using! s.cfg.family.shape s.param (Nat.le_succ _)

theorem chart : s.polar.Chart s.reg := /-impl-/ by
  simpa only [polar, record_def] using! s.cfg.family.chart s.param (Nat.le_succ _)

theorem physics : s.polar.Physics s.g := /-impl-/ by
  simpa only [g, polar, record_def] using! s.sound.physics

theorem motion : s.polar.Motion s.g s.bright := /-impl-/ by
  unfold bright
  simpa only [g, polar, root, record_def] using! s.sound.motion

/-! Rates at horizons. -/

theorem deriv_q_c : deriv s.polar.q s.polar.c = s.κ := /-impl-/ by
  simpa only [κ, polar, record_def, Model.axis, dir, one_mul, mul_one] using!
    s.sound.deriv_Q_horizon .inner

theorem deriv_q_d : deriv s.polar.q s.polar.d = -s.χ := /-impl-/ by
  simpa only [χ, polar, record_def, Model.axis, dir, neg_one_mul, mul_neg_one] using!
    s.sound.deriv_Q_horizon .outer

/-! Location of second horizon. -/

theorem through_iff (t y) {n : X 3} (hn : len n = 1) :
    (s.polar.event t y n) 0 ≤ Red.lip * len (s.polar.event t y n) ↔ y ≤ s.polar.d := /-impl-/ by
  simpa only [polar, record_def, s.sound.coord_event t y hn] using!
    (s.sound.at_event t y hn).through_iff

theorem before_iff (t y) {n : X 3} (hn : len n = 1) :
    (s.polar.event t y n) 0 < Red.lip * len (s.polar.event t y n) ↔ y < s.polar.d := /-impl-/ by
  simpa only [polar, record_def, s.sound.coord_event t y hn] using!
    (s.sound.at_event t y hn).before_iff

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Seed
