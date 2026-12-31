module

public import OAI.NumberTheory.Langlands.AG.EO.CutCharge
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.AG.Bend.Formula
import OAI.NumberTheory.Langlands.AG.Concrete.CArtClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-!
# Charge of cut: closure
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] [ChowField k]

@[scoped instance 100]
theorem cutChargeAPI : EO.CutChargeAPI k := by
  have := ChowField.prime (k := k)
  have := ChowField.perfect (k := k)
  exact Bend.cutChargeAPI (ringChar k)

end OAI.NumberTheory.Langlands.AG.Concrete
