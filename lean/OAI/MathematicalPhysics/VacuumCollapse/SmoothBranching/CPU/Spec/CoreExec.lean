module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession

/-!
# Execution contract: spectral kernels

We want the Taylor coefficients used by the printer to be computable to high
precision. As a basic building block we need to compute a spectral convolution
kernel from the associated temporal multiplier.

Thanks to shell bounds it is enough to have the temporal mask executable on
a compact domain in each chart. No condition of computable *tail* precision
beyond this is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param Feas

/-- Evaluation of a two-chart mask on the compact parts. -/
def MaskExec [Session] (p : Precision) (W : Work) (m : Var Mask) : Prop :=
  ∀ ⦃U : Work⦄, U ⊒[model] W →
    ∀ v : Var ℝ, Comp (plan p) U v → Here U (|v| ≤ 2) →
      Comp (plan p) U (m.1 v) ∧ Comp (plan p) U (m.2 v)

class CoreExecAPI : Prop where
  mask [Session] {p : Precision} {W : Work} {m : Var Mask} {k : Hy ℕ}
      (hm : MaskExec p W m) (good : ∀ [Point], Active W → Shell k 0 m)
      (std : Std YY k) (decay : Ev (2 ≤ k))
      {v : Var ℝ} (hv : Comp (plan p) W v) :
      Comp (plan p) W (core m.1 v)
  moment [Session] {p : Precision} {W : Work} {j : Hy ℕ}
      (std : Std YY j) {v : Var ℝ} (hv : Comp (plan p) W v) :
      Comp (plan p) W (core (moment j) v)
  window [Session] {p : Precision} {W : Work} {v : Var ℝ}
      (hv : Comp (plan p) W v) :
      Comp (plan p) W (win v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
