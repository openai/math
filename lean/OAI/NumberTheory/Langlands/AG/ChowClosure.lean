module

public import OAI.NumberTheory.Langlands.AG.ChowLemma

import OAI.NumberTheory.Langlands.AG.ChowProof
import OAI.NumberTheory.Langlands.AG.LynFactsClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! # Closure of Chow's lemma -/

namespace OAI.NumberTheory.Langlands.AG

public theorem chowLemma : ChowLemma := by
  have := lynFacts
  have := ampleAPI
  have := Grass.api
  exact chowLemmaProof

end OAI.NumberTheory.Langlands.AG
