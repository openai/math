module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Regular
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.RegularFrob

/-!
# Closure property for the Gauss ring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open LatticeModifications

lemma Root.uniformRing {p : Nat.Primes} {Z : Type} {e : ℕ → Z → AinfC p} (h : Root e) :
    FieldSetup.Scope.UniformRing (p := p) h.ring where
  const := Regular.const
  turn hx i := Regular.frob h i hx
  closed _ := Regular.close

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
