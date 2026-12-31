module

public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.Digit.Proof.Coherent

/-! # Closure of API -/

public section

namespace OAI.NumberTheory.Langlands.Digit

theorem api : API := by
  let := shellAPI
  exact Proof.api

end OAI.NumberTheory.Langlands.Digit
