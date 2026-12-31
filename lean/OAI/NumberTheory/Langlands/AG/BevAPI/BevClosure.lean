module

public import OAI.NumberTheory.Langlands.AG.BevAPI.BevAPI
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Bev.RialtoProof
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

public section

namespace OAI.NumberTheory.Langlands.AG
open scoped Concrete

theorem BevAPI.proved (k : Type) [Field k] [ChowField k] : BevAPI k := by
  have := ampleAPI
  have := ChowField.prime (k := k)
  have := ChowField.perfect (k := k)
  have := PerfectRing.toPerfectField k (ringChar k)
  exact Bev.main

end OAI.NumberTheory.Langlands.AG
