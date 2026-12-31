module

public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarSpec

/-!
# Stronger regularity of the conformal metric

See the end regularity in the introduction and "The outer end" in parts/causal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

sb_fix_matrix

open Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise

/--
`C^{1,1/2}` regularity up to the boundary: in a chart about each boundary point,
on the completion `D`, there is a derivative satisfying the half-Hölder condition.
Uses relative differentiability *including* at points on Scri. No notion of derivative
from beyond Scri is needed.
-/
def Sky.Strong {M : Mfd 4} (h : Lor M) (P D : Set M) : Prop :=
  ∀ x ∈ D \ P, ∃ c : OpenPartialHomeomorph M (V 4), IsChart M 3 c ∧ x ∈ c.source ∧
    let S := {z | z ∈ c.target ∧ c.symm z ∈ D}
    let H : V 4 → Mat 4 4 := (h.inChart c).mat
    ∃ A : V 4 → V 4 →L[ℝ] Mat 4 4, (∀ z ∈ S, HasFDerivWithinAt H (A z) S z) ∧
      ∃ C, ∀ z ∈ S, ∀ w ∈ S, ‖A z - A w‖ ≤ C * √‖z - w‖

namespace Far

/-- A stronger estimate in the far model, enough to give `Sky.Strong`. -/
def StrongEst (h : V 4 → Mat 4 4) (T : ℝ) : Prop :=
  ∀ b (s : ℝ) (a : V 2), s < T → ‖a‖ < 2 →
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (tx (0 : ℝ) (tx s a)), 0 < z 0 →
      √(z 0) * ‖fderiv ℝ (fderiv ℝ (localMetric b h)) z‖ ≤ C

lemma StrongEst.mono {h : V 4 → Mat 4 4} {T T' : ℝ}
    (he : StrongEst h T) (ht : T' ≤ T) : StrongEst h T' :=
  fun b s a hs => he b s a (hs.trans_le ht)

end Far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
