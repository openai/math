module

public import OAI.NumberTheory.Langlands.AddEnv.API
public import OAI.NumberTheory.Langlands.ExReg
import OAI.NumberTheory.Langlands.AddEnv.Book
import OAI.NumberTheory.Langlands.AddEnv.StampEnv
import OAI.NumberTheory.Langlands.AddEnv.Scroll

/-! # Additive arithmetic realization -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

/-- Construct augmented symbols (finite local modifications),
then exact completion of their segment envelope. -/
theorem proof [ExRegAPI] : AddEnvAPI where
  realize _ S := realize_plan (design S).env (proto_regular S).env (proto S).saturated_env

end OAI.NumberTheory.Langlands.AddEnv
