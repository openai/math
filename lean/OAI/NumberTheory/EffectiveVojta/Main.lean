module

public import OAI.NumberTheory.EffectiveVojta.Algorithm.ProofSearch
public import OAI.NumberTheory.EffectiveVojta.EquationsOnAffinePatches
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCorrectness
public import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianTransfer
public import OAI.NumberTheory.EffectiveVojta.Jacobian.IntegerBound
import OAI.NumberTheory.EffectiveVojta.Extraction.Dictionary

/-!
# Effective truncated Vojta inequality in bounded degree

The searches `solve` and `prescribe` use a single finite configuration.
`algorithms_correct` proves partial recursiveness and termination with the
specified output on every promised input. The last three theorems package
these witnesses and the geometric foundations of Theorem A.
-/

public section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel

-- Large instance trees for our nested data (query, answer).
set_option synthInstance.maxSize 1000

private noncomputable def req : Request Algorithm.Promise Algorithm.Reject :=
  Algorithm.request (Transfer.transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound)

/-! ## Algorithms -/

/-- Closed search configuration expanded to a tree of constructors and natural literals. -/
noncomputable def config : Config := explicit_value% req.cfg

/-- Algorithm for constant-finding mode (run steps 0,1,..., stop at first output). -/
@[expose] noncomputable def solve : Input →. Cut × ℤ :=
  Algorithm.solve config.step

/-- Algorithm for prescribed-constant mode. -/
@[expose] noncomputable def prescribe : Input × ℤ →. Cut :=
  Algorithm.prescribe config.step

/-! ## Verification -/

private theorem config_eq : config = req.cfg := by explicit_rfl

private theorem dictionary : Traceable req.trail := by agree_dict

/-- Partial recursiveness, termination and correctness under the promises.
See `SolverSpecification`. -/
theorem algorithms_correct : SolverSpecification solve prescribe := by
  unfold solve prescribe
  rw [config_eq]
  apply Algorithm.verified_of_sound req.cfg.step req.cfg.solve_partrec
  intro q hq
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp (req.halts q hq)
  exact ⟨a, ha, req.sound dictionary q a ha⟩

/-! ## Results -/

/-- Uniform solver returning the equation of the exception
and a positive integer constant. -/
theorem solve_correct : UniformSolver := algorithms_correct.theorems.1

/-- Uniform solver returning the equation of the exception
for any prescribed integer constant, for positive dimension. -/
theorem prescribed_correct : PrescribedConstantSolver := algorithms_correct.theorems.2

/-- Theorem A of *Effective truncated Vojta inequalities and the Subspace Theorem*. -/
theorem effective_truncated_height_inequality : EffectiveTruncatedHeightInequality :=
  ⟨solve_correct, prescribed_correct, foundations⟩

end OAI.NumberTheory.EffectiveVojta
