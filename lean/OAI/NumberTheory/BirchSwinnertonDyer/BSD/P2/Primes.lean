module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Mixed prime bands

Definitions for the upper bound on mixed differences, and for the prime-power
terms in the energy. All level integrals use probability Haar measure on colors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Common MeasureTheory

/-- The oriented prime-power term, for positive exponent `j`. -/
def primeBand (F : Level) (l : Nat.Primes) (j : ℕ) (p q : Profile) : ℝ :=
  Real.log l * (frobLaw F l j).expect fun h ↦
    ∫ x : F.Time, x.R * p.down F x * q.down F (x * ⟨j * Real.log l, h⟩)

/-- Both orientations summed over positive exponents in `J`. -/
def primeSum (F : Level) (l : Nat.Primes) (J : Set ℕ+) (p q : Profile) : ℝ :=
  ∑' j : J, (primeBand F l j.val p q + primeBand F l j.val q p)

def primePair (F : Level) (primes : Set Nat.Primes) (J : Set ℕ+) (p q : Profile) : ℝ :=
  p.mu * q.nu + q.mu * p.nu - ∑' l : primes, primeSum F l J p q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
