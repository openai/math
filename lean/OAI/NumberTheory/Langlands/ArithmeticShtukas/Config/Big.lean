module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

/-!
# Enlarged finite ban for Era laws

Worlds supplied for P5 will only rely on these primes.
The size parameter depends on the setup, not the finite ban.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

variable {F : Type} [Field F] [NumberField F]
variable (g : Config F)

class ValidBig : Prop where
  strong (p : Nat.Primes) : p ∉ g.S₀ → g.setup.Strong p

lemma strong [g.ValidBig] (p : Nat.Primes) : p ∉ g.S₀ → g.setup.Strong p :=
  ValidBig.strong p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
