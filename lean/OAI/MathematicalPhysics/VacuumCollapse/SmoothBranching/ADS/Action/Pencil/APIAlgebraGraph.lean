module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraPencil

/-!
# Principal graph constraint

Principal polarizations lie on the gradient graph, as enforced
by the excess penalty.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open CEFE Matrix
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise

sb_fix_matrix

class GraphAPI : Prop where
  inject {q e ζ h v} (hu : column ζ ⬝ᵥ h = 1) (hv : K q e ζ h *ᵥ v = 0) :
    inject ζ *ᵥ (extract q h *ᵥ v) = v
  grad {q e ζ h v} (hu : column ζ ⬝ᵥ h = 1) (hv : K q e ζ h *ᵥ v = 0)
      (i : Fin 4) :
    (fun a => v (Sum.inr (i, a))) = (Complex.I * ↑(ζ i)) • (conn q h *ᵥ v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pencil
