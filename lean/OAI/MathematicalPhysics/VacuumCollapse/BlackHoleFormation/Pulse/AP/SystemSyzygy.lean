module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations

/-! # Symmetric subsidiary system

First-order differential identities among the equations. We only state
and use estimates for the lower-order terms; this avoids passing any
particular presentation of the identities to the PDE argument. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open Filter Topology

variable (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt)

def defect : ℝ :=
  ‖F e l s p‖ + ‖fun j : Fin 4 => A e s p j‖ + ‖fun j : Fin 4 => B e l s p j‖

def Fcurl (i j k : Fin 4) (m : Fin 6) : ℂ :=
  D e (fun r => F e l s r j k m) p i +
  D e (fun r => F e l s r k i m) p j +
  D e (fun r => F e l s r i j m) p k

def ABcurl (j : ℕ) : ℂ :=
  D e (fun r => B e l s r j) p 3 +
  pair (D e (fun r => A e s r j) p) (rc ((s p).Z p.w)) -
  pair (D e (fun r => A e s r (j + 1)) p) ((s p).Y p.w (l p)) -
  pair (D e (fun r => B e l s r (j + 1)) p) ((s p).Z p.w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
