module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore

/-!
# Spatial-end model matching charges

Interface for the homogeneous model step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false
@[expose] public section
noncomputable section

open News Ultra
open scoped Matrix Matrix.Norms.Elementwise

class BlueprintAPI : Prop where
  place {o : Rose} {m : ℝ} {c : Hy Charge} :
    o.Valid → 0 < m → Ev (Charge.Valid c) →
    (∀ n : Hy (V 3), Ev (n ∈ sky) →
      (Charge.C c n - 2 * m / rad (sp (o.U n)) ^ 3) ≺ 1) →
    ∃ b : Hy Blueprint, ‖Blueprint.B b - 1‖ ≺ 1 ∧
      Ev (0 < Blueprint.m b ∧ Blueprint.Valid b o c ∧
        (Charge.Static c o m → Blueprint.T b = 0 ∧ Blueprint.m b = m))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
