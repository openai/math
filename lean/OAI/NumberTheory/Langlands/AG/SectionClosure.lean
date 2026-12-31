module

public import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.AG.CartierProof

/-! # Closure of SectionCartierAPI -/

public section

namespace OAI.NumberTheory.Langlands.AG

theorem sectionCartierAPI (k : Type) [CommRing k] : SectionCartierAPI k := by
  have := cartierAPI
  constructor
  · intro X _ hx I hf hp hd
    obtain ⟨s, -, e⟩ := (CartierAPI.dense hx hf hp hd).stamped
    exact ⟨s, e⟩
  · intro X _ hx s hd
    exact s.regular_of_dense hx hd

namespace Concrete
attribute [scoped instance] sectionCartierAPI
end Concrete
end OAI.NumberTheory.Langlands.AG
