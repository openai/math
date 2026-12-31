module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

/-!
# Hodge multiplicities for Paper 8

Interface to trace of a pullback on a filtered grade of algebraic de Rham
cohomology, over a characteristic-zero field. The archimedean local parameter
can be specified via the multiplicities obtained from these traces, together
with (at real places) the étale trace of complex conjugation.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

/-- Intended semantics:
`grTrace X i a g` is the trace of `g` acting by pullback on
`gr^a_F H^i_dR(X)`. -/
class HodgeTrace where
  grTrace {K : Type} [Field K] [CharZero K] (X : Var K)
    (i : ℕ) (a : ℤ) (g : End X.obj) : K

export HodgeTrace (grTrace)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
