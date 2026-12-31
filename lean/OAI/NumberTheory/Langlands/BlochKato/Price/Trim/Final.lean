module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Chain
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Holder
import OAI.NumberTheory.Langlands.BlochKato.Price.Trim.Sparse

/-! # Trim action and chain rigidity for downstream use -/

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Trim

public theorem trimAPI : TrimAPI := by
  exact ⟨trimAction, Chain.eq_trim⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Trim
