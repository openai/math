module

public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Continuity of scalars
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

instance BSD.Common.padicContinuousSMul (p : ℕ) [Fact p.Prime] : ContinuousSMul ℤ_[p] ℚ_[p] :=
  have h : Isometry (fun x : ℤ_[p] => (x : ℚ_[p])) := fun _ _ => rfl
  ⟨(h.continuous.comp continuous_fst).mul continuous_snd⟩

end OAI.NumberTheory.BirchSwinnertonDyer
