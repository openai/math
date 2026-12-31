module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF

/-!
# Positive mass

Interface for the ADM tag in the positive-mass examples (Ia, In1).
Strict timelikeness is open here near a center with an exact Schwarzschild end.
Does not use a positive mass theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

/-- Existence and strict future timelikeness of ADM four-momentum,
in the given marking. -/
def Data.PositiveMass (d : Data) : Prop :=
  ∃ P, d.HasADM P ∧ rad (sp P) < P 0

class PositiveAPI : Prop where
  nbhd {j : ℕ} (hj : 100 ≤ j) {d : Data} {m R : ℝ} :
    Wide j d → d.StaticEnd m R → 0 < m →
    ∃ v, WideOpen j v ∧ d ∈ v ∧ ∀ e ∈ v, Data.PositiveMass e
  rest {j : ℕ} (hj : 100 ≤ j) {d : Data} {m : ℝ} :
    Strong j m 0 d → d.HasADM (tx m 0)
  fine {d : Data} {m : ℝ} :
    d.SmoothVac → d.Fine m → d.HasADM (tx m 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
