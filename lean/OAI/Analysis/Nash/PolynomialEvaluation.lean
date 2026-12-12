module

public import OAI.Analysis.Nash.Operations
public import OAI.Analysis.Nash.Theory
public import OAI.NumberTheory.Transcendence.Basic

/-! # Evaluating algebraic-coefficient polynomials on complex Nash germs -/

set_option autoImplicit false

public section

namespace OAI.Analysis.Nash.NashAt

open OAI.NumberTheory.Transcendence Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℂ}
variable [NashTheory]

lemma aeval_qbar {y : (ι → ℂ) → κ → ℂ} (hy : NashAt x y) (p : MvPolynomial κ qbar) :
    NashAt x (fun t => MvPolynomial.aeval (y t) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp_rw [MvPolynomial.aeval_C]
    exact nashAt_of_mem_aclQ analyticAt_const (.of_forall fun _ =>
      IntermediateField.mem_acl.mpr ((mem_algebraicClosure_iff.mp a.property).tower_top _))
  | add _ _ h g => simp_rw [map_add]; exact h.add g
  | mul_X _ i h => simp_rw [map_mul, MvPolynomial.aeval_X]; exact h.mul (hy.apply i)

end OAI.Analysis.Nash.NashAt
