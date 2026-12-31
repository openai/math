module

public import OAI.NumberTheory.Langlands.AG.SpreadAPI

/-! # Proper spreads out (API) -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

class SpreadProper : Prop where
  proper {k : Type} [CommRing k] : InvSystem.Spreads k Proper

end OAI.NumberTheory.Langlands.AG
