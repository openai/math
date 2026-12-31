module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import Mathlib.Analysis.Calculus.ContDiff.Comp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral

/-!
# Smooth divided differences with a parameter
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

open Set

/-- Parameter version of `contDiffAt_slopeMap`: vary not only the two
arguments of the divided difference, but the function as well. -/
theorem contDiffAt_slopeMap_param
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : P → E → F} {p : P} {x u : E} {k : ℕ∞}
    (h : ∀ t ∈ uIcc (0 : ℝ) 1,
      ContDiffAt ℝ (k + 1 : ℕ∞) (Function.uncurry f) (p, x + t • u)) :
    ContDiffAt ℝ k (fun z => slopeMap (f z.1) z.2) (p, x, u) := by
  simp only [slopeMap_def]
  refine contDiffAt_intervalIntegral fun t ht => joint_of_contDiffAt ?_
  apply ContDiffAt.fderiv (f := fun z : ℝ × P × E × E => f z.2.1)
    (g := fun z => z.2.2.1 + z.1 • z.2.2.2) (n := ↑(k + 1))
  · exact (h t ht).comp (f := fun z : (ℝ × P × E × E) × E => (z.1.2.1, z.2))
      ((t, p, x, u), x + t • u) (by fun_prop)
  · fun_prop
  · simp

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
