module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Merlin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.History.History

/-!
# Merlin bridge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open BSDSpec.Laurent

variable (S : Finset Nat.Primes) (two : ⟨2,Nat.prime_two⟩ ∈ S)
variable (C : P4.Context) {I : Finset ℝ} (live : (I : Set ℝ) ⊆ C.model.axes)

include two in
lemma valid_spell :
    ∃ A : Chronicle (rig C live) (world S), A.Rules ∧
      ∀ d, Nonempty (A.Represents d (spell S (sheet C live d) live)) := by
  exact ⟨History.chronicle S live, History.rules live two, fun d => ⟨History.represents S live d⟩⟩

abbrev merlin : Merlin (rig C live) (world S) where
  spell d := spell S (sheet C live d) live
  valid := valid_spell S two C live

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
