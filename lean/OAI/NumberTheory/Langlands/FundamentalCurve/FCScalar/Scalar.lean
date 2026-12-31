module

public import OAI.NumberTheory.Langlands.Base.Scalar

/-!
# Scalar convention for FC

Use `open scoped OAI.NumberTheory.Langlands.FundamentalCurve.FCScalar` **only** in contexts with
abstract
`B : Base`, e.g. an apex theorem quantified over B.

The scope installs the data `B.scalarAlgebra`, to avoid needing e.g.

    give : letI := B.scalarAlgebra;...

This only works when B is abstract, since `B.R.k` only remembers
the projection B.R and the data need not be unique at that type!
We want typeclass synthesis to literally see that projection on
the variable B. Don't use if e.g. two bases with definitionally
equal projections are in play, or bases are concrete.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FCScalar

attribute [scoped instance] Base.scalarAlgebra

scoped instance (B : Base) [B.Valid] : B.ScalarCompat := B.scalarCompat

end OAI.NumberTheory.Langlands.FundamentalCurve.FCScalar
