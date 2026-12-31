module

public import OAI.NumberTheory.Langlands.AddEnv.API
import OAI.NumberTheory.Langlands.AddEnv.Proof
import OAI.CategoryTheory.Langlands.Closure

/-! # Closing additive arithmetic realization -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open CategoryTheory.Langlands

open scoped Ac

set_option autoImplicit false

theorem addEnvAPI : AddEnvAPI := by
  exact @proof exRegAPI

end OAI.NumberTheory.Langlands.AddEnv
