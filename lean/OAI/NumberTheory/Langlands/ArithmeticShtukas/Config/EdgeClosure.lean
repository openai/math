module

public import OAI.NumberTheory.Langlands.ToriEdge
import OAI.NumberTheory.Langlands.EdgeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Tori.FitProof
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure

/-!
# Closing edge comparisons
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] (g : Config F) {I : Type*}

theorem edgeLaw (B : Finset Nat.Primes) (u : Filter I) :
    g.EdgeLaw B u := by
  have := haveLocale
  have := Tori.fit
  exact g.edgeProof ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
