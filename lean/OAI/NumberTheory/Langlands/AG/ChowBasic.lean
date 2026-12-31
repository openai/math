module

public import OAI.NumberTheory.Langlands.AG.BivCore
public import OAI.NumberTheory.Langlands.AG.ChowSupport

/-!
# Rational Chow theory data

The same BM theory applies to all spaces, both ordinary and perfected.
Its bivariant operations (`Op`) require additionally `[Biv (Space k)]`.

Intended for perfect fields in positive characteristic. Properties are
specified separately as Propositions, and the construction of the data
with these properties is separate again.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k]

/-- Minimal data for Chow theory: BM homology and the supported class
on point closures. On ordinary quasi-projective schemes use the
reduced closure; in general take a choice of normalization. -/
class ChowBM extends BM (Space k) where
  /-- Class of a point closure, supported there. -/
  germ {X : Space k} (x : X.Pt) : CH (locus (closure {x}))

variable {k} [ChowBM k]

/-- Cycle class of a point. -/
def cl (X : Space k) (x : X.Pt) : CH X :=
  push (locus.incl _) (ChowBM.germ x)

end OAI.NumberTheory.Langlands.AG
