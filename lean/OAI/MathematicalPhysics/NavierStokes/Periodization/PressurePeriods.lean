module

public import OAI.MathematicalPhysics.NavierStokes.Periodization.ClassicalProblem
import OAI.MathematicalPhysics.NavierStokes.Periodization.SeparatedData

/-!
# Periods of a pressure potential

If a smooth scalar function has periodic gradient, each spatial period
changes the function by a constant. Matching these constants on the three
coordinate periods splits the function into periodic and linear parts.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Periodization

open Set

open Filter Function
open scoped Topology ContDiff RealInnerProductSpace

variable {p : R3 → ℝ} {y : R3} {L : ℝ}

lemma period_increment (diff : Differentiable ℝ p) (per : Periodic (grad p) y) (x : R3) :
    p (x + y) - p x = p y - p 0 := by
  have d : Differentiable ℝ (fun x => p (x + y)) :=
    diff.comp (differentiable_id.add (differentiable_const y))
  have zero (z : R3) : fderiv ℝ (fun x => p (x + y) - p x) z = 0 := by
    rw [← innerSL_grad, grad_op.sub (d z) (diff z), grad_op.comp_add_right, per z,
      sub_self, map_zero]
  simpa using is_const_of_fderiv_eq_zero (d.sub diff) zero x 0

lemma grad_linear (c : R3) (x : R3) : grad (innerSL ℝ c) x = c := by
  apply ext_inner_right ℝ
  intro y
  rw [← dot_eq_inner, dot_grad_real, ContinuousLinearMap.fderiv, innerSL_apply_apply]

theorem split_periodic_pressure (hL : 0 < L) (smooth : ContDiff ℝ ∞ p)
    (per : ∀ g : cubicLattice L, Periodic (grad p) (g : R3)) :
    ∃ c : R3, ∃ q : R3 → ℝ, ContDiff ℝ ∞ q ∧
      (∀ g : cubicLattice L, Periodic q (g : R3)) ∧
      (∀ x, grad q x = grad p x - c) ∧ (c = 0 → p = q) := by
  let c : R3 := WithLp.toLp 2 fun i => (p (EuclideanSpace.single i L) - p 0) / L
  have diff := smooth.differentiable (by simp)
  let q x := p x - innerSL ℝ c x
  refine ⟨c, q, smooth.sub (innerSL ℝ c).contDiff, periodic_cubic fun i x => ?_,
    fun x => ?_, fun zero => funext fun x => by simp [q, zero]⟩
  · unfold q
    have inc := period_increment diff (per ⟨_, single_mem_cubicLattice i L⟩) x
    simp only [map_add, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      conj_trivial, c, mul_div_cancel₀ _ hL.ne']
    exact sub_eq_sub_iff_sub_eq_sub.mpr (inc.trans (add_sub_cancel_left ..).symm)
  · unfold q
    rw [grad_op.sub (diff x) (innerSL ℝ c).differentiableAt, grad_linear]

/-- A spatial period of the velocity near t is a period of the pressure gradient at t. -/
theorem periodic_pressure_gradient {ν t : ℝ} {u : ℝ → R3 → R3}
    (per : ∀ᶠ s in 𝓝 t, Periodic (u s) y)
    (pde : ∀ x, HasDerivAt (fun s => u s x)
      (ν • coordLaplacian (u t) x - advect (u t) (u t) x - grad p x) t) :
    Periodic (grad p) y := by
  intro x
  have equal := (pde (x + y)).unique ((pde x).congr_of_eventuallyEq (per.mono fun _ h => h x))
  have same : (fun z => u t (z + y)) = u t := funext per.self_of_nhds
  rw [← coordLaplacian_comp_add_right, ← advect_comp_add_right, same] at equal
  exact sub_right_inj.mp equal

end OAI.MathematicalPhysics.NavierStokes.Periodization
