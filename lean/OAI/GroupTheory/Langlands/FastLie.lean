module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# Direct routes to common classes of a Lie quotient

Opt in `open scoped OAI.GroupTheory.Langlands.FastLie` for faster elaboration. Synthesizing
e.g. `∀ i, CompactSpace (q i).G` via indirect chains can be expensive.
-/

public section

namespace OAI.GroupTheory.Langlands.FastLie

open NumberTheory.Langlands

variable {K : Type*} [Group K] [TopologicalSpace K] (q : LieQuotient K)

scoped instance (priority := 2000) : CompactSpace q.G := inferInstance
scoped instance (priority := 2000) : IsTopologicalGroup q.G := inferInstance
scoped instance (priority := 2000) : SecondCountableTopology q.G := inferInstance
scoped instance (priority := 2000) : T2Space q.G := inferInstance

end OAI.GroupTheory.Langlands.FastLie
