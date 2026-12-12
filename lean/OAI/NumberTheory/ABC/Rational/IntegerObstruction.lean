module

public import OAI.NumberTheory.ABC.Rational.Saving
public import OAI.NumberTheory.ABC.Certificate
public import OAI.NumberTheory.ABC.Seed
public import Mathlib.Algebra.Field.ZMod

/-!
# Integer obstruction

The §2 finite obstruction in a form adapted to §4. Here the three
alternatives satisfy elementary divisibility and size hypotheses,
instead of any reference to normalized places.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt

/-- §2 finite obstruction for integer probes. -/
def IntegerObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ), ¬ ∃ growth : ℕ,
    ∃ᶠ T : ℕ in atTop,
      ∃ (Row Col : Type) (_ : Fintype Row) (_ : Fintype Col)
        (_ : DecidableEq Col) (_ : Nonempty Row) (_ : Nonempty Col)
        (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T ^ growth ∧
        Fintype.card Col ≤ T ^ growth ∧
        Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col) ∧
        (∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) ∧
        ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x : W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar * (T * (p : ℝ) ^ (seed.s - 1)))
            (σ.rho * (T * (p : ℝ) ^ (seed.s - 1)))

end OAI.NumberTheory.ABC.Rational
