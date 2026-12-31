module

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs

/-!
# Convenience class for separated finite type schemes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k]

/-- A separated finite type scheme over the base. -/
class FTSep (X : Space k) : Prop extends QcSepScheme X where
  ft : FiniteType (toPt X)

lemma FTSep.finiteType (X : Space k) [FTSep X] : FiniteType (toPt X) :=
  FTSep.ft

instance (X : Space k) [QP X] : FTSep X where
  ft := QP.finiteType X

end OAI.NumberTheory.Langlands.AG
