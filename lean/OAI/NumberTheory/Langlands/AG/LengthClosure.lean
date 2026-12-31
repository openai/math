module

public import OAI.NumberTheory.Langlands.AG.Length

import OAI.NumberTheory.Langlands.AG.Concrete.ExactClosure
import OAI.NumberTheory.Langlands.AG.G.Dev.Lens
import OAI.NumberTheory.Langlands.AG.G.Dev.Retract

/-! Exactness of length/cycle. Closure target. -/

public section

namespace OAI.NumberTheory.Langlands.AG

theorem gLengthExact (k : Type) [Field k] : GLengthExact k := by
  have := Concrete.gBasic k
  have := G.Dev.skyAPI k
  have := G.Dev.lengthAPI k
  exact G.Dev.exactAPI k

namespace Concrete
attribute [scoped instance] gLengthExact
end Concrete

end OAI.NumberTheory.Langlands.AG
