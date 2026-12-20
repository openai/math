module

public import OAI.NumberTheory.BSD.Central.Deck.Core
public import OAI.NumberTheory.BSD.C08.Core.Defs

/-!
# Deck coming from a rotation

Just a shorthand for the compatibility condition in the extension theorem
(whose input alignment is stated using a Deck, whereas its output on renewal
uses rotations).
-/

public section

namespace OAI.NumberTheory.BSD.Deck

variable {G : PhaseGroup} (D : Deck G) {pr : Set Nat.Primes}
variable {V : PlaceEnv D.A pr} (R : Rot V G)

structure Split : Prop where
  code_eq : D.Code = R.Code
  tr_eq : D.tr = R.tr

variable {D R} {B : D.A.Bundle} {U : B.Cut}

theorem Split.code (s : D.Split R) (h : D.Code B U) : R.Code B U := by
  rwa [← s.code_eq]

theorem Split.of_code (s : D.Split R) (h : R.Code B U) : D.Code B U := by
  rwa [s.code_eq]

theorem Split.tr (s : D.Split R) (B : D.A.Bundle) (U : B.Cut) (z) :
    R.tr B U z = D.tr B U z := by rw [s.tr_eq]

theorem Split.laws (s : D.Split R) : Laws D.A G R.Code R.tr := by
  rw [← s.code_eq, ← s.tr_eq]
  exact D.laws

end OAI.NumberTheory.BSD.Deck
