module

public import OAI.NumberTheory.Langlands.Digit.RowAPI
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Digit.RowProof.ConstantRows

/-! # Closure of RowAPI -/

public section

namespace OAI.NumberTheory.Langlands.Digit

theorem rowAPI : RowAPI := by
  let := api
  exact { rowFacts := fun _ _ _ _ _ _ => RowProof.facts RowProof.constantRows }

end OAI.NumberTheory.Langlands.Digit
