module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Safety

/-! Any integral operator (even from outside the global palette) has
a countable set of axes away from which it commutes with supported operators.
No tameness or ambiguity bound on that operator. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory

variable (R : Realization)

theorem safe [R.World] (f : R.W ⟶ R.W) (hf : f.Integral) :
    ∃ t : Set ℝ, t.Countable ∧ ∀ s, Disjoint s t →
      (∀ x ∈ R.realSupport s, Commute (End.of f.arch) x) ∧
      ∀ p x, x ∈ R.Fsupport p s → Commute (End.of (f.adic p)) (R.fc p x) := by
  exact R.safety f hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
