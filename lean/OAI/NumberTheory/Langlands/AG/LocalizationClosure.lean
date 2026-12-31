module

public import OAI.NumberTheory.Langlands.AG.GLocalization

import OAI.NumberTheory.Langlands.AG.G.Dev.Lens
import OAI.NumberTheory.Langlands.AG.Concrete.ExactClosure
import OAI.NumberTheory.Langlands.AG.G.Dev.Clear
import OAI.NumberTheory.Langlands.AG.G.Dev.Heat
import OAI.NumberTheory.Langlands.AG.ExtensionClosure

/-! G localization. Closure target. -/

public section

namespace OAI.NumberTheory.Langlands.AG

theorem gLocalization (k : Type) [Field k] [Fact (ringChar k).Prime]
    [PerfectRing k (ringChar k)] : GLocalization k := by
  have := Concrete.gBasic k
  have := G.Dev.skyAPI k
  have := G.Dev.lengthAPI k
  have := extensionAPI
  have := G.Dev.beadBoundary (k := k)
  exact G.Dev.localization k (fun _ => G.Dev.ember)

namespace Concrete
attribute [scoped instance] gLocalization
end Concrete

end OAI.NumberTheory.Langlands.AG
