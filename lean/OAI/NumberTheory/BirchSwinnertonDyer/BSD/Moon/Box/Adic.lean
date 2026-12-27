module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Strat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Cofin

/-!
# Adic objects

Constructible coefficients in the cofinite-primary formalism.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon.Box

variable {X Y : Land}

/-- Cofinite-primary constructible. Total cofinite cohomology
at every stalk, and on every integral test lisse on some dense open. -/
structure Adic (p : Nat.Primes) (A : Box X) : Prop where
  cofin : ∀ x, Cofin p (A.stalk x).H
  strat : A.StratLisse

variable {p : Nat.Primes} {A : Box X}

theorem Adic.primary (h : Adic p A) : Primary p A :=
  fun x => (h.cofin x).primary

theorem Adic.pull (h : Adic p A) (f : Y ⟶ X) : Adic p (pull f A) :=
  ⟨fun y => h.cofin (f y), h.strat.pull f⟩

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
