module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision

/-! The smooth division property for ordinary real local calculus.
We use the general division construction from `Man.Division`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff FastInstances

theorem factor_real {E : Type} [NormedField E] [NormedAlgebra ℝ E] [CompleteSpace E] :
    Factor ℝ E where
  factor := by
    intro ι _ _ x f i hf _ he
    rw [hood_real] at he ⊢
    let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    refine ⟨Division.quot p f, ?_, he.mono fun y hy =>
      (Division.smul_quot (f := p) (g := f) (x := y) hy).symm⟩
    refine (Eventually.and hf.smoothNear he.eventually_nhds).mono fun y hy => ?_
    have hn : fderiv ℝ p y ≠ 0 := by
      rw [ContinuousLinearMap.fderiv]
      exact fun e => one_ne_zero
        (DFunLike.congr_fun e (fun _ : ι => (1 : ℝ)))
    exact Division.contDiffAt_quot le_rfl p.contDiff.contDiffAt
      (hy.1.of_le (by simp)) hn hy.2

instance : Factor ℝ ℝ := factor_real

instance : Factor ℝ ℂ := factor_real

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
