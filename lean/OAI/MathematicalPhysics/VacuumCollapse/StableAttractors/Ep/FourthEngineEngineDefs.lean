module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineInterference
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadius

/-!
# Interior engine step (EEngine, EIClose)

The interference iteration of EIClose is grouped with the outer
iteration of Close. One step must show that the mixed acceleration ball
is preserved, with room in valuation. The nominal inverse producing
the step state has to meet much finer bounds on this ball than the
general propagation bound allows.

All operations here are at bounded cap x on the full time axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

variable [Epoch]

/-- Acceleration input ball at given cap: slot forcing plus a small
remainder, also small after propagation by the nominal inverse. -/
def accGood (x : ℝ) (f : ℋ TenF) : Prop :=
  ∃ s : ℋ TenF, Slot 0 (-uBudget) s ∧
    (workV 20).Band root x (-3.34 * b) (f - s) ∧
    engineV.Band root x (-1.83 * b) (respond (State.field (f - s)))

/-- Additional detector estimate on a normalized clean variation. -/
def HasSlow (h : ℋ TenF) : Prop :=
  ∃ y : ℋ TenF, ((workV 20).restrict ClearIn).Cap a y ∧
    (workV 20).Band root 0.05 (-0.1 * b) (h - y)

/-- Nonlinear correction to be fed back. -/
def accCorrection [Cur] (ℓ : TenF → TenF) (u : XState) : TenF :=
  ℓ u.h - ℓ 0 - (law.F (gStar + u.h) - law.F gStar - varF u.h u.M)

/-- Interior engine step conclusion at cap x.
The acceleration ball is sandwiched between two band bounds.
Given interference, good acceleration and jump data, recover
a step state by nominal inversion with nominal interference included;
it's affordable and gives clean variations; and the correction lies
in the same acceleration ball with a strict power gain. -/
structure EngineKit (x : ℝ) : Prop where
  zero : accGood x 0
  add {f g : ℋ TenF} : accGood x f → accGood x g → accGood x (f + g)
  smul {f : ℋ TenF} {r : ℋ ℝ} : K.Bd 0 r → accGood x f → accGood x (r • f)
  slot {f : ℋ TenF} : Slot 0 (-uBudget) f → accGood x f
  big {f : ℋ TenF} : (workV 20).Band root x (-4 * b) f → accGood x f
  small {f : ℋ TenF} : accGood x f → (workV 20).Band root x (-1.69 * b) f
  step {ℓ : ℋ (TenF → TenF)} {f : ℋ TenF} {c : ℋ (ℤ → FVec)} :
    Interference bendRadius x ℓ → accGood x f →
    engineV.frame.Bd (-uBudget - 0.10) c →
    let u : ℋ XState := respond (ℓ 0 + f, c, 0)
    engineV.Band root x (-(uBudget - 0.061)) u ∧
    Clean ((K.val ^ (uBudget - 0.061)) • u.h) ∧
    HasSlow ((K.val ^ (uBudget - 0.061)) • u.h) ∧
    accGood x ((K.val ^ (0.01 : ℝ)) • accCorrection ℓ u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
