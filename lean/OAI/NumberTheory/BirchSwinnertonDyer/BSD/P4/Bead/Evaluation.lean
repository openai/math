module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Evaluations
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.EvaluationImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Filter
variable {C : Context}

theorem exists_evaluation (B : Bead C) (τ : ℕ) (ht : τ = 1 ∨ τ = 2) :
    ∀ᶠ h in atTop, ∃ v : B.Evaluation τ h, v.Good := by
  exact EvaluationImpl.exists_evaluation B τ ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
