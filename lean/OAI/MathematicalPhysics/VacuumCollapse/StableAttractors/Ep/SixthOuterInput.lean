module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork

/-!
# Inputs to Outer from Part V

All in powers.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER

variable [Epoch]

/-- Macro-past homogeneous exclusion for the linearization at G.
A thin extra collar is allowed both on the equation hypothesis and
the cap hypothesis. No equation or vanishing required at macrotime 0. -/
def OuterKernel (G : ℋ TenF) : Prop :=
  let d := workV (20 + K.val ^ (-0.0005 : ℝ))
  ∀ u : ℋ TenF, d.Cap (Epoch.big 500000) u → d.past.Null (law.linF G u) →
    (workV 20).past.Null u

structure OuterInput (G : ℋ TenF) : Prop where
  band : (workV 25).Band 0 1 (-0.9 * b) (G - gStar)
  repeats : (workV 25).Repeats T G
  solved : (workV 20).Null (law.F G)
  kernel : OuterKernel G

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
