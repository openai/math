module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common Complex

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

def archLogDeriv (r : Irr Gal(K/ℚ)) : ℂ → ℂ :=
  archLD r.artin.dPlus r.artin.dMinus r.artin.logConductor

def primeTerm [Places K] (r : Irr Gal(K/ℚ)) (j : Nat.Primes × ℕ+) (s : ℂ) : ℂ :=
  (frobLaw K j.1 j.2).expect r.char *
    exp (-s * ((j.2 : ℝ) * Real.log j.1 : ℝ)) * Real.log j.1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
