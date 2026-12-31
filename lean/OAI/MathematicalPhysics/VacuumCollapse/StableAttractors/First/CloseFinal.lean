module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRealizes

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Select -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Spin

-- internal

/-!
# Correction theorem ([V] D12)

The rough vacuum disk is obtained from a successful selection of
statistical waves (`Select`) by an iteration (`Spin`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

public section
noncomputable section

open Red

attribute [local instance] Run.curr

/-- Exists an internal disk giving the prescribed rough solution of the
vacuum reduction with cap, with statistical realization at each point. -/
theorem correction [Cut] [Run] {p : ℕ} (hp : fuel p + 50 ≤ baseReg) :
    ∃ c : ℋ (X 4 → Cell),
      Ev (Solve.Rough p per well ((well+lip)/2) c (fun t => (wheel t).g)) ∧
      ∀ u : ℋ (X 4), Ev (u ∈ cube) → ∃ a : ℋ Met, Realizes u (c u) a := /-impl-/ by
  obtain ⟨η, s, hs⟩ := Close.ready
  exact ⟨_, (hs.finish hp).1, fun u hu => ⟨_, (hs.finish hp).2 u hu⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
