module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase

/-!
# Calendar ray test

Interface to ray geometry for the high-frequency estimate (`High.API`).
See `High.Test` (Cf. Cw).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High

set_option autoImplicit false

@[expose] public section

noncomputable section

open CPU Param Set Ultra

class TestAPI [Clock] [Drum] : Prop where
  windows :
    ∃ κ C : Hy ℝ, Std YY κ ∧ Std YY C ∧ Ev (0 < κ ∧ 0 < C) ∧
    ∀ η : Hy ℝ, Std YY η → Ev (η ∈ Ioc 0 1) →
    ∃ Q : Hy ℝ, Std YY Q ∧ Ev (0 < Q) ∧
    ∀ t : Hy ℝ, Ev (Param.Y ≤ yr t) →
      Ev (Test (cyl 0.131 (t - logTime (hc t) ^ 6) (t + logTime (hc t)))
        g₀ (hc t) κ C Q η)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High
