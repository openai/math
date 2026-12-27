module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Assembly.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Bridge.Supplies

/-!
# Arithmetic models and Blackboard grids
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.FullSha.Blackboard

/-- Existence of a fixed model, a pinset, and Qbar compatibility. -/
theorem exists_bridge (X : Surface) :
    ∃ (O : Type) (_ : CommRing O) (M : Sketch O X.n),
      Nonempty (Bridge X M) ∧ Nonempty (M.Pins X.g) := by
  exact Assembly.main X

/-- Evaluation grids over all high levels; the set of exceptional
primes depends only on the fixed model. -/
theorem Bridge.supplies {O : Type} [CommRing O]
    {X : Surface} {M : Sketch O X.n} (B : Bridge X M) (P : M.Pins X.g) :
    ∃ S, B.Supplies P S := by
  exact Bridge.supplies_impl B P

end BSD.FullSha.Blackboard

end OAI.NumberTheory.BirchSwinnertonDyer
