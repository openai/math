module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Modeling probe propagation

Cd3, Cf.

* `emit`: complex wave operator.
* `Quick`: negligible residual through all derivatives at point.
* `Fades`: negligible as spacetime distribution. Used for the waves
  themselves and cross terms; allows ignoring environment signal
  changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra WJ Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Wave operator with given coefficients. -/
def emit {ι : Type*} [Fintype ι] (l : V 4 → LC ι ℝ)
    (f : V 4 → ι → ℂ) (x : V 4) : ι → ℂ :=
  (l x).toComplex.resid (j2 f x)

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def Quick (f : Hy (X → E)) (x : Hy X) : Prop :=
  ∀ n : ℕ, Ev (ContDiffAt ℝ n f x) ∧ jnorm n f x ≺[poly] 1

def Fades (f : Hy (V 4 → E)) (x : V 4) : Prop :=
  ∃ U ∈ 𝓝 x, Ev (ContinuousOn f U) ∧
    ∀ a : V 4 → E →L[ℝ] ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ U →
      (∫ y, a y (f y)) ≺[poly] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves
