module

public import OAI.NumberTheory.Langlands.AG.Wrap
import OAI.NumberTheory.Langlands.AG.ColoringBundle

/-! # Envelope closures -/

namespace OAI.NumberTheory.Langlands.AG

public theorem classifierExists (k : Type) [CommRing k] : ClassifierExists k := by
  exact ⟨fun h => by
    obtain ⟨i, hi, -⟩ := palette.exists_classifier h
    exact ⟨_, i, _, hi⟩⟩

public theorem wrapAPI (k : Type) [Field k] : WrapAPI k := by
  exact ⟨palette.Branch_colorable, fun h => by
    obtain ⟨i, hi, hp⟩ := palette.exists_classifier h
    exact ⟨⟨i, hi, hp⟩⟩⟩

end OAI.NumberTheory.Langlands.AG
