module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawBounds

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorLawProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorUtilities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# Tuned law variation bounds

Facts on independent-input variations after tuning. See Interior.LawProof
(sensor algebra including time locality); Interior.Law for notation and
Interior.Nominal for the linearized operator with injection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

open Fourth.I -- internal

/-- Power bounds and algebraic facts (Interior.LawBounds), for each given loss. -/
theorem variationBounds (ε : ℝ) (hε : 0 < ε) : Usually (VariationBounds ε) := /-impl-/ by
  generic e =>
    have := demand% ladder
    exact (demand% sensors (ε/2) (by positivity)).bounds (by linarith)

/-- Can change either or both inputs negligibly. -/
theorem varF_congr : Usually (
    ∀ {h g : ℋ ER.TenF} {m n : ℋ (ℤ → ℝ)},
      (workV 20).Cap 2 h → (workV 20).Null (h-g) → (View.all K ℤ).Tiny (m-n) →
      (workV 20).Null (varF h m - varF g n)) := /-impl-/ by
  generic e =>
    have := demand% ladder
    have : Ground := ⟨demand% Ep.wedges⟩
    intro h g m n
    rw [← full.zero, ← streamV.zero]
    exact (demand% sensors 1 zero_lt_one).congr Weight.zero wedge20
      (full_mono (Ev.all (by norm_num)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
