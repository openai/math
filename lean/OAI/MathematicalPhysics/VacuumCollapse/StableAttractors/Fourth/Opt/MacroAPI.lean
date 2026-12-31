module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.EventAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Macro

-- internal

/-!
# Availability of macro crossing charts

See `Opt.Macro` for the interface. Proof behind this API; in
particular via `Opt.EventAPI` (front construction in regular coordinates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

public section
noncomputable section

open Ep (K)

/-- A common radius for macro crossings under a given clearance margin. -/
theorem exists_supply :
    Usually (∀ R : Region, ∀ δ : ℋ ℝ, K.Mag 0 δ → Ev (0 < δ) →
      ∃ ρ : ℋ ℝ, Supply R R.rulings δ ρ) := /-impl-/ by
  apply good_builders.mono
  intro _ hb R
  have good : Builders.Good R R.rulings (builders R) :=
    Classical.epsilon_spec (hb R)
  exact good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
