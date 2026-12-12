module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Hecke
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

/-!
# The degree-one prime series for Dedekind zeta
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open OAI.NumberTheory.Transcendence Arith

/-- For every continuation, the prime series counting degree-one places
gives the (negative) orders in the half-plane as residues. -/
public theorem zeta_hasResidues {K : Type} [Field K] [NumberField K] {g : ℂ → ℂ}
    (hg : IsContinuation K g) :
    HasResidues (fun p => ((Arith.Prime.PIT.ones K p).card : ℂ) * dLog p)
      (fun s => -((meromorphicOrderAt (meromorphicZeta g) s).untop₀ : ℂ)) := by
  have := Thesis.assemblyStepLTheory.{0}
  rw [hg.meromorphicZeta_eq_L]
  simpa [PeriodRelations.Frobenius.CharacterSums.weight] using hecke_hasResidues (1 : CFT.Hecke K)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
