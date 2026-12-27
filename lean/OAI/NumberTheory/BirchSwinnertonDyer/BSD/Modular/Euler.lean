module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Fricke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.EulerImpl.EulerImpl

/-!
# Low conductor Euler comparison

Let x be a nonzero central symbol whose Hecke eigenvalues match
the elliptic curve away from finitely many primes. The geometry of
Kummer classes used in the proof of weak modularity also gives exact
local comparisons for x at primes of low conductor exponent.

[`EulerImpl`](EulerImpl/EulerImpl.lean) proves the comparisons by passing from
additive reductions of the symbol to the Tate representation at an
auxiliary prime. `Matched.spherical` recovers the Frobenius trace as
the Hecke eigenvalue. For an Iwahori-new symbol, `Matched.iw_new` gives
a degree-one Euler factor whose prime coefficient is the negative
of the Weyl eigenvalue. At level q²,
`Matched.second` uses vanishing under U and a Fricke eigen-relation
to show that the Euler factor has degree zero.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common Auto Filter

structure Matched (E : EC ℚ) (x : Raw ℂ) : Prop where
  nonzero : x ≠ 0
  central : Central x
  eigen : ∀ᶠ q in cofinite, hecke q x = E.ap q • x

namespace Matched

variable {E : EC ℚ} {x : Raw ℂ} {q : Nat.Primes}

theorem spherical (h : Matched E x) (hq : FixedAt q ⊤ x) :
    E.degree q = 2 ∧ hecke q x = E.ap q • x := by
  exact EulerImpl.spherical h.nonzero h.central h.eigen hq

theorem iw_new (h : Matched E x) (hq : NewAt q x)
    {σ : ℤ} (hs : σ ^ 2 = 1) (he : weyl q • x = σ • x) :
    E.degree q = 1 ∧ E.ap q = -σ := by
  exact EulerImpl.iw_new h.nonzero h.central h.eigen hq hs he

theorem second (h : Matched E x) (hq : FixedAt q (LocalLevel.borel q 2) x)
    (hu : up q x = 0) {σ : ℤ} (he : fricke q 2 • x = σ • x) :
    E.degree q = 0 := by
  exact EulerImpl.second h.nonzero h.central h.eigen hq hu he

end Matched
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
