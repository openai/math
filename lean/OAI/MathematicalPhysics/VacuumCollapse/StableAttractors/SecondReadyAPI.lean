module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondCfg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-! # Station parameter hierarchy

The generic Epoch choices satisfy `Ready`, which implies the
more minimal `EReady` needed early on.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open scoped Price Tactic.Generic
namespace Source.Config

instance (c : Config) [h : c.Ready] : c.EReady := /-impl-/ by
  refine ⟨?_, ?_, ?_⟩
  · price only [h.large]
  · apply lt_of_lt_of_le _ h.wide
    calc
      _ < c.count ^ 2 := by price only [h.large, h.count]
      _ ≤ _ := Nat.pow_le_pow_right (by price only [h.large, h.count]) (by decide)
  · have : 2 ≤ c.N := by price only [h.large, h.count, h.late]
    exact lt_of_lt_of_le (pow_lt_pow_right₀ (by omega) (by decide : 2 < 100))
      (h.deep.trans (by price only [h.high]))

end Source.Config

theorem Ep.ready_by_schedule : BySchedule cfg.Ready := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder_by_schedule
    constructor
    all_goals dsimp only [cfg]
    case odd =>
      exact ⟨_, by unfold root; rw [mul_comm]⟩
    all_goals price

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
