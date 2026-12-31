module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg.SystemReg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-! # Basic regularity rules -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped ContDiff

attribute [ap_reg]
  ContDiffAt.fst ContDiffAt.snd ContDiffAt.prodMk ContDiffAt.sum
  ContDiffAt.add ContDiffAt.neg ContDiffAt.sub ContDiffAt.mul
  ContDiffAt.smul ContDiffAt.fun_smul ContDiffAt.pow
  ContDiffAt.inv ContDiffAt.fun_inv
  ContDiffAt.clm_apply ContDiffAt.clm_comp ContDiffAt.fderiv_right_succ

open SmoothBranching

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {x : E} {ι : Type*} {l : Filter ι}

variable [NormedField K] [NormedAlgebra ℝ K]
  {f g : E → K}

@[ap_reg] theorem cd_div (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hg0 : g x ≠ 0) : ContDiffAt ℝ n (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hg0)

attribute [ap_reg] ContDiffAt.div_const

theorem tends_div_const {a : ι → E → K} (hf : TendsCAt n l a f x) (c : K) :
    TendsCAt n l (fun i y => a i y / c) (fun y => f y / c) x :=
  hf.post (contDiffAt_id.div_const _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg
