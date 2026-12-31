module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Road.Ready
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteRecord

/-! # Criterion for obtaining the continuous path of emitting stations -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Braid

set_option autoImplicit false

public section

/--
Given the raw hull, we can weave stations equipped with spectral gaps
along the path. This is the last interface before diagonal extraction.
-/
class API : Prop where
  insert : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ r : Road, r.Ready k →
    ∃ S : Schedule, (∀ n, r.pitch n ∣ S.ticks n) ∧
      Braided S.ticks (fun n => r.raw n 1)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Braid
