module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinMoreDefs
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Rotation lift -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

/-- Infinitesimal rotation lifted to spinors. In Pauli notation `-i/2 σ(a)`. -/
def spinCross (a : V 3) : Q →L[ℝ] Q :=
  let b : ℂ := ⟨a 1, a 2⟩
  (-I / 2) • ((Complex.ofReal (a 0) • coordOne + conj b • coordTwo).prod
    (b • coordOne - Complex.ofReal (a 0) • coordTwo))

/-- Rotation of spinors with angular velocity `a` for time `t`. -/
def rotLift (a : V 3) (t : ℝ) : Q →L[ℝ] Q :=
  NormedSpace.exp (t • spinCross a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
