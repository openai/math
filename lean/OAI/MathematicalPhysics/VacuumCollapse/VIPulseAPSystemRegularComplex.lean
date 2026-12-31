module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg.SystemRules

/-! # Complex regularity rules -/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace BlackHoleFormation.Pulse.AP
open scoped Reg

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped ContDiff

ap_rules ap_ofReal [ℝ] : Complex.ofReal where n z :=
  Complex.ofRealCLM.contDiff.contDiffAt
ap_rules ap_re [ℂ] : Complex.re where n z :=
  Complex.reCLM.contDiff.contDiffAt
ap_rules ap_im [ℂ] : Complex.im where n z :=
  Complex.imCLM.contDiff.contDiffAt
ap_rules with_diff ap_conj [ℂ] : starRingEnd ℂ where n z :=
  Complex.conjCLE.contDiff.contDiffAt
ap_rules ap_star [ℂ] : star where n z :=
  Complex.conjCLE.contDiff.contDiffAt

ap_rules ap_normSq [ℂ] : Complex.normSq where n z := by
  change ContDiffAt ℝ n (fun x : ℂ => x.re * x.re + x.im * x.im) z
  ap_reg

ap_rules ap_complex_mk [ℝ, ℝ] : Complex.mk where n z :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt

-- Branching on a fixed predicate (not depending on point or index).

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Prop} [Decidable p]
ap_rules ap_ite [E, E] : ite p where n z := by
  by_cases h : p
  · simp only [ite_eq_left h]
    exact contDiffAt_fst
  · simp only [ite_eq_right h]
    exact contDiffAt_snd
end

end BlackHoleFormation.Pulse.AP

end
end

end OAI.MathematicalPhysics.VacuumCollapse
