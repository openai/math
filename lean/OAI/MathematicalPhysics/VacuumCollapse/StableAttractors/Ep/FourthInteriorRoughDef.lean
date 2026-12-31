module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw

/-!
# Rough a priori estimate (EInvert)

We give an estimate entirely in powers, with any band cap in a wide
prescribed range. For the reduced linearized equation we require sufficiently
large exponential growth rate. The auxiliary C-wave has no such restriction.
All rates must be bounded and nonnegative.

An all-axis estimate follows immediately by varying the endpoint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

/-- Rough estimate at rate γ. Only test through t
(as always, ambient derivatives). -/
def RoughEstimate {ι : Type} [Fintype ι] (γ : ℋ ℝ)
    (P : ℋ ((X 4 → ι → ℝ) → X 4 → ι → ℝ)) : Prop :=
  ∀ (t : ℋ ℝ) {x c : ℝ}, x ∈ Set.Icc eps0 (Epoch.big 600000) →
    ∀ {u : ℋ (X 4 → ι → ℝ)},
      let d := ((workV 20).growth γ).through t
      d.Cap x u → d.Band 100 x c (P u) → d.Band 100 x (c + 0.001 * b) u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
