module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveEnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced

/-!
# Uniqueness and constraint propagation for AP evolution

The boundary condition (as for energy uniqueness) is local: at points
with a putative error, check barriers with outflow normals. E.g.,
no jump conditions at corners.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Causality condition on a real covector, orientation the sign of σ. -/
def State.Causal (s : State) (w l σ : ℝ) (ξ : Row) : Prop :=
  let x := (ξ 3).re
  let y := (pair ξ (s.Y w l)).re
  0 ≤ σ * x ∧ 0 ≤ σ * y ∧ Complex.normSq (pair ξ (s.Z w)) ≤ x * y

def OutNormal (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (σ : ℝ) (p : Pt) (φ : Pt → ℝ) : Prop :=
  (s p).Causal p.w (l p) σ (D e (fun q => (φ q : ℂ)) p)

def apMat (e : ℝ) (l : Pt → ℝ) (s : Pt → State)
    (i : Fin 4) (p : Pt) : State →L[ℝ] State :=
  apLaw.A i (apParam e l p, s p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
