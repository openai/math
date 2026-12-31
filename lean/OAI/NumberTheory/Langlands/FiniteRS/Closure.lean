module

public import OAI.NumberTheory.Langlands.FiniteRS.API
import OAI.NumberTheory.Langlands.FiniteRS.TheoryProof
import OAI.NumberTheory.Langlands.FiniteRS.InputClosure
import OAI.NumberTheory.Langlands.LocalTateClosure

public section
namespace OAI.NumberTheory.Langlands.FiniteRS

theorem theory : Theory := by
  have t := localTate
  exact @theory_core crossingInput (fun k _ _ _ _ _ => fourierScale k)
    (fun _ _ _ _ => inferInstance)

end OAI.NumberTheory.Langlands.FiniteRS
