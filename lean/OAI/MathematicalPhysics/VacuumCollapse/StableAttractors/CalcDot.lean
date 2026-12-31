module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The dot product as a bilinear map

Lightweight helper; no `Axes` needed; definitional computation on application.
For general coordinate axes see `Axes.dotL`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- Dot product as a continuous bilinear map. -/
def dotCLM (ι : Type*) [Fintype ι] : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ).toContinuousBilinearMap

theorem dotCLM_apply (x y : ι → ℝ) : dotCLM ι x y = x ⬝ᵥ y := rfl

theorem Extensions.HasDerivAt.dotProd {f g : ℝ → ι → ℝ} {t : ℝ} {u v : ι → ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (u ⬝ᵥ g t + f t ⬝ᵥ v) t :=
  ((StableAttractors.dotCLM ι).hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
