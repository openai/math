module

public import OAI.MathematicalPhysics.NavierStokes.WholeSpace.Formulation
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.Analysis.VectorCalculus.Intrinsic
import OAI.Analysis.HeatKernel.Kernel

/-!
# The pointwise kernel equation characterizes the bounded mild solution

At a positive time the time integral is taken for almost every spatial
point. No time continuity or measurability of the path is assumed on
the pointwise side. Boundedness and the integral equation recover the
solution of the Banach-space Volterra equation.
-/

namespace OAI.MathematicalPhysics.NavierStokes.WholeSpace

public section

open Analysis.VectorCalculus Analysis.HeatKernel
open _root_.MeasureTheory

theorem divergenceFree_iff (a : Space → Space) : DivergenceFree a ↔ Solenoidal a := by
  constructor <;> rintro ⟨loc, h⟩ <;> refine ⟨loc, ?_⟩
  · simpa only [dot_eq_inner, grad_eq_gradient] using h
  · simpa only [dot_eq_inner, grad_eq_gradient] using h

theorem gaussian_eq_kernel (t : ℝ) : gaussian t = gaussianKernel t :=
  funext fun x => (KernelOperators.gaussianKernel_real t x).symm

theorem oseenDerivative_eq (t : ℝ) (i j k : Fin 3) :
    oseenDerivative t i j k = oseenCoefficient i j k t := by
  funext x
  unfold oseenDerivative oseenCoefficient
  simp only [gaussian_eq_kernel, RCLike.ofReal_real_eq_id]
  rfl

theorem oseen_quadratic (t : ℝ) (y a : Space) :
    ∑ i, ∑ j, ∑ k,
      (oseenDerivative t i j k y * a j * a k) • EuclideanSpace.single i 1 =
    oseen t y (outer a a) := by
  conv_rhs => rw [← sum_unitVec (oseen t y (outer a a))]
  simp only [KernelOperators.oseen_apply, oseenDerivative_eq, mentry_outer, Finset.sum_smul,
    mul_assoc, unitVec]

theorem quadraticTerm_eq (ν : ℝ) (v : ℝ → BoundedVelocity) (t : ℝ) (x : Space) :
    quadraticTerm ν v t x = BoundedMild.integrand ν v t x := by
  funext s
  exact integral_congr_ae (.of_forall fun y => oseen_quadratic _ y (v s (x - y)))

theorem mild_iff {ν : ℝ} (hν : 0 < ν) (f : BoundedVelocity) {T : ℝ} (hT : 0 ≤ T)
    (v : ℝ → BoundedVelocity) :
    IsBoundedMildSolution ν f T v ↔ BoundedMild.Solves ν f T v := by
  have free (t : ℝ) (ht : 0 < t) :
      heat (ν * t) (f : Space → Space) = fun x => ∫ y, gaussian (ν * t) y • f (x - y) := by
    rw [heat, ite_eq_right (mul_pos hν ht).ne', gaussian_eq_kernel]
    rfl
  rw [← BoundedMild.kernel_iff hν]
  constructor
  · intro h
    refine ⟨fun _ => h.initial, h.bounded, fun t ht => ?_⟩
    simpa only [BoundedMild.Balance.iff_integrableOn_and_eq, quadraticTerm_eq, free t ht.1]
      using h.duhamel t ht
  · intro h
    refine ⟨h.init hT, h.bounded, fun t ht => ?_⟩
    simpa only [BoundedMild.Balance.iff_integrableOn_and_eq, quadraticTerm_eq, free t ht.1]
      using h.equation t ht

theorem solvesClassicallyAt {ν t : ℝ} {u : ℝ → Space → Space}
    (h : BoundedMild.SmoothFlowAt ν u t) :
    SolvesClassicallyAt ν u (BoundedMild.recoveredPressure ν u) t := by
  refine ⟨h.smooth, h.pressure, ?_, ?_⟩
  · intro x
    rw [← coordDivergence_eq_trace]
    exact h.free x
  · intro x
    have hx : ContDiffAt ℝ 2 (u t) x :=
      ((h.smooth x).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
    rw [← coordLaplacian_eq_laplacian hx, ← advect_eq_fderiv, ← grad_eq_gradient]
    exact h.pde x

theorem maximal_evolution {ν : ℝ} (hν : 0 < ν) {f : BoundedVelocity}
    (hf : DivergenceFree f) :
    IsMaximalEvolution ν f (BoundedMild.lifespan ν f)
      (BoundedMild.solution ν f) (BoundedMild.velocity ν f) where
  positive := BoundedMild.lifespan_pos hν f
  solves _ hb hl := (mild_iff hν f hb _).mpr (BoundedMild.solves hν hl)
  maximal _ hb w h := BoundedMild.maximal hν ((mild_iff hν f hb w).mp h)
  represents _ ht hl := BoundedMild.velocity_ae hν ⟨ht, hl⟩
  classical := by
    refine ⟨BoundedMild.recoveredPressure ν (BoundedMild.velocity ν f), fun t ht hl => ?_⟩
    have h := BoundedMild.smoothFlowAt hν ((divergenceFree_iff _).mp hf) ⟨ht, hl⟩
    exact solvesClassicallyAt h

end

end OAI.MathematicalPhysics.NavierStokes.WholeSpace
