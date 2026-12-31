module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Gauge

/-!
# A premise on sequences of launch centers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

set_option autoImplicit false

@[expose] public section

open Filter Interior PDE
open scoped ContDiff Matrix.Norms.Elementwise

/-- Exactly what's provided by `ReadyToSplice.centers`. -/
def Premises [Target] [BaseStation] [BiGauge] [BiSeries] [Scene] [LaunchBase]
    (c : ℕ → Data) : Prop :=
  Centers c ∧ (∀ᶠ n in atTop, SpliceWitness (c n)) ∧
    ∀ᶠ n in atTop, ∃ ε : ℝ, 0 < ε ∧ ∀ {d : Data} {Λ : ℝ},
      ContDiffOn ℝ ∞ d inputDisk →
      (∀ x ∈ inputDisk, d.VacAtΛ Λ x) →
      |Λ| ≤ ε →
      CBall (Scene.j0 + 1) inputDisk (d - c n) ε →
      Fits n d Λ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch
