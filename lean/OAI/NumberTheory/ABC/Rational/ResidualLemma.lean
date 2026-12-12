module

public import OAI.NumberTheory.ABC.Rational.ResidualCondition
public import OAI.NumberTheory.ABC.Rational.Directions
public import OAI.NumberTheory.ABC.Vanishing.Statement

/-!
# Three polynomial representatives of one jet

The transfer step (§4.5) from an auxiliary polynomial as in §3
to `HasResidual`. We don't need positivity or smallness of ε here,
only that the jet length lost in translation is sufficiently small
relative to the allowance for reducing the multiplicity budget:
`s * ρ ≤ ε / 2`.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Rational

open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing

/-- Given an auxiliary polynomial nonzero at the pair of values
at the target, produce the residuals `HasResidual`.
The three polynomials need only satisfy the addition relation at
the label points. The matrices `fromDir` are the three coordinate
changes used to pose the vanishing conditions on the auxiliary
polynomial in §3. -/
def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar

end OAI.NumberTheory.ABC.Rational
