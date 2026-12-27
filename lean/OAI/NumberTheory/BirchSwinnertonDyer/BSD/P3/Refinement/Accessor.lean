module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Thesis
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API

/-!
# Accessor for the phase actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open P2 SharedCat _root_.CategoryTheory CategoryTheory Common.Hodge
variable {R : Realization} [R.World] {z : ℝ}
variable {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I]
variable (B : AxBlock (Axis z) I)

theorem phaseActions_choice :
    M.phaseActions n B = (M.exists_phaseActions n B).choose := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
