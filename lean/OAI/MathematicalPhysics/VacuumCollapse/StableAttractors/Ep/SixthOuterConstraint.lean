module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthViewWork

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Frequency

-- internal

/-!
# Quantitative constraint estimate

Use the whole-axis rough C-wave estimate of EInvert. The constant 1
in the frequency assumption is for convenience of the Engine API.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic
open ER

theorem constraint_bd : Usually (∀ {g : ℋ TenF} {c : ℝ},
    (workV 20).Cap 1 g →
    (workV 20).Bd (-0.1 * b) (g - gStar) →
    (workV 20).Bd c (law.F g) →
    (workV 20).Bd (c + 0.01 * b) (law.C g) ∧
    (workV 20).Bd (c + 0.01 * b) ((law.freeze g).ein g)) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Outer.Desk := demand% Outer.Desk.usually
    intro g c hc hd hf
    exact (Outer.Near.of_close Outer.width20 hc hd).constraint hf

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
