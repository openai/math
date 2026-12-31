module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Gentle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessDefs

/-!
# The anchor metric conditions

Local qualitative criteria; quantitative versions in Config.lean.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

/-- Derivative budget for the anchor to control levels through n. -/
def fuel (n : ℕ) : ℕ := 4*n + 1000

/-- Metric with temporal zeroth coordinate. -/
def Temp (g : Met) : Prop := ∀ x, x ≠ 0 → Temporal (g x)

/-- A Killing witness at the positive time pole, at every scale. -/
def Pole (g : Met) : Prop :=
  ∀ t : ℝ, 0 < t → HasWit false (fun x => g (t • x)) (X.cons 1 0)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
