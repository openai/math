module

public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Base.Sector
public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.FrobLaw

/-! Artin motions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.Palette

variable {R : Arith} {F : GField} (A : Palette R F) (P : PrimePlaces R)

/-- Sector selection at the given palette. -/
def pick (p : Nat.Primes) (e : P.Eval p) : FinPlace F :=
  letI := inhabitedFinPlace F
  Classical.epsilon fun v => e.Picks (A.place v)

/-- Return by arithmetic Frobenius on the sector. -/
def artin : PrimeMotion P Gal(F/ℚ) :=
  ⟨(ramPrimes F)ᶜ, fun p e => (A.pick P p e).arFrob ℚ⟩

end ArithmeticIntersections.Palette

namespace Base

/-- The finite Artin motion of a base. -/
def artin (B : Base) (F : GField) : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion B.P Gal(F/ℚ) :=
  (B.pal F).artin B.P

lemma artin_retained (B : Base) (F : GField) : (B.artin F).retained = (ramPrimes F)ᶜ := rfl

lemma artin_h (B : Base) (F : GField) (p : Nat.Primes) (e : B.P.Eval p) :
    (B.artin F).h p e = (B.sector p e F).arFrob ℚ := rfl

end Base
end OAI.NumberTheory.Langlands
