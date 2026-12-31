module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service

/-!
# Service with width variation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Rush Supply Emission
variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {P : Nat.Primes} {l : g.Scope P}
variable {L : Ac.{0}} [Tensor L]


/-- Service with varying lamp. -/
structure WideService (g : FieldSetup E) (L : Ac.{0}) [Tensor L] (P : Nat.Primes) where
  scope : g.Scope P
  script : Script
  reels : WideFilm scope L script

namespace WideService

variable (Q : WideService g L P)

abbrev service : Service g L P :=
  ⟨Q.scope, Q.script, Q.reels.film, Q.reels.dials⟩

abbrev reel : Variable L Q.script ℝ := Q.reels.reel

end WideService

end OAI.NumberTheory.Langlands.ArithmeticShtukas
