module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneKnob
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Paint

-- internal

/-!
# Actual sill charts, as functions of the tuning parameters

Dependency: downstream of definition of uncut host.
Use `(sillOn x a).shift (mark i)` for epoch i.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

/-- Gate chart in a trial host, with center/coframe repainted accordingly. -/
public def sillOn [Epoch] : ℋ (Knob → Addr → Sill) := /-impl-/
  fun k => Tune.Paint.gateOn (Tune.Paint.trial k)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
