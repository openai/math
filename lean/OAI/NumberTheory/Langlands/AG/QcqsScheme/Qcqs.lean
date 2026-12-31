module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

/-! # qcqs schemes -/

public section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k]

/-- A quasi-compact, quasi-separated scheme. Convenience class. -/
class QcqsScheme (X : Space k) : Prop extends IsScheme X where
  compact : CompactSpace X.Pt
  quasiSeparated : QuasiSeparated (toPt X)

attribute [instance] QcqsScheme.compact

end OAI.NumberTheory.Langlands.AG
