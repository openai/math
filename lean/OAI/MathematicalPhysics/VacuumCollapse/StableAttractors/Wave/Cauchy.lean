module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bundled forms of the wave right-hand side

`principal E p` applied to the array of second derivatives
`(∂ᵢ∂ⱼ u)ᵢⱼ` (outer index spatial) agrees definitionally with
`p.acc u`. Similarly `lower E ι a.low` on first jets agrees
with `a.lower`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

variable {E F B : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup B]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ B]
variable [FiniteDimensional ℝ E]

/-- `LinearMap.toContinuousBilinearMap` for normed spaces. -/
def toBil [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F →ₗ[ℝ] B) :
    E →L[ℝ] F →L[ℝ] B :=
  T.toContinuousBilinearMap

variable (E)

/-- Principal acceleration, bilinear in coefficients and array
of second derivatives (outer derivative spatial). -/
def principal : WP →L[ℝ] (Fin 3 → Fin 4 → E) →L[ℝ] E := by
  refine toBil (LinearMap.mk₂ ℝ (fun p z =>
    (∑ i, ∑ j, p.1 i j • z i j.succ) + ∑ i, (2 * p.2 i) • z i 0) ?_ ?_ ?_ ?_)
  · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
    exact fun _ _ _ => add_add_add_comm ..
  · intro r _ _
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm 2 r,
      smul_add, Finset.smul_sum, smul_smul]
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    exact fun _ _ _ => add_add_add_comm ..
  · intro r _ _
    simp only [Pi.smul_apply, smul_add, Finset.smul_sum, smul_comm _ r]

variable (ι : Type) [Fintype ι]

/-- Lower terms, bilinear in coefficients and jet. -/
def lower :
    (Option (Fin 4) → ι → ι → ℝ) →L[ℝ]
    (Option (Fin 4) → ι → E) →L[ℝ] (ι → E) := by
  refine toBil (LinearMap.mk₂ ℝ (fun p z i =>
    ∑ k, ∑ j, p k i j • z k j) ?_ ?_ ?_ ?_)
  all_goals intro a _ _; funext i
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · simp only [Pi.smul_apply, Finset.smul_sum, smul_comm _ a]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Cauchy
