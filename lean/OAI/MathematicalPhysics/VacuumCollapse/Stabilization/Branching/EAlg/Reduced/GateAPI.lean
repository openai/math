module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Damping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateEinsteinAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Gate attenuation

Transfer of the sharp periodic damping result to the metric and constraint waves
in the variables used at the gate. At station scale σ = 2t, the unweighted
(metric-wave) transport has sharp growth at most −1, so even the transports with
frequency weights are strictly decaying if the ray frequency exponent times the
weight power is less than one. Thus the ray-adapted positive energies needed
for the high-order estimates exist by the Lyapunov argument. See Ha2 and the
ray damping test used at the gate.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.EAlg

open SmoothBranching.Gate SmoothBranching.WJ
open scoped Topology ContDiff Matrix.Norms.Elementwise

local notation "X" => V 4
local notation "M" => Mat 4 4

class GateDampedAPI : Prop where
  gate_damped {P : ℝ} {g : X → M} {S : X → PDE.Ein.Settings}
      {e : X → Energies} {γ : ℝ → X} {χ : ℝ} {m : ℕ}
      (hP : 0 < P) (hc : |χ| ≤ 1) (hm : ((m : ℝ) + 1/2) * χ < 1)
      (pg : Function.Periodic g (tx P 0))
      (pS : Function.Periodic S (tx P 0))
      (pe : Function.Periodic e (tx P 0))
      (hr : ∀ t, let x := γ t
            ContDiffAt ℝ 2 g x ∧ (∀ᶠ y in 𝓝 x, Sliced (g y)) ∧
            ContDiffAt ℝ 1 S x ∧ ContDiffAt ℝ 1 e x ∧
            Damped (S x) (ten (g x))
              (Einstein.constraint (SmoothBranching.Gate.Auxiliary.stationSample g S x)) (j1 e x)) :
    SmoothBranching.Gate.Auxiliary.Damped m P g S γ χ

export GateDampedAPI (gate_damped)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced
