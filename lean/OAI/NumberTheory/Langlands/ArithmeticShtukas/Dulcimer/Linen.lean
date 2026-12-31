module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraAPI
import OAI.NumberTheory.Langlands.LatticeModifications.RepIntegral

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open LatticeModifications FieldSetup

theorem pristine [Ledger.OrchestraAPI]
    {F : Type} [Field F] [NumberField F]
    (g : Config F) (d : Shell g)
    {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S) (p : Nat.Primes) (hp : p ∉ S) :
    (setup g d).Pristine p := by
  have h : p ∉ g.S₀ := fun e => hp (hs e)
  exact ⟨(Ledger.OrchestraAPI.pristine g h).unram,
    fun v => (setup g d).same_Bv v (g.good h).discF,
    (setup g d).same_shearP p (g.good h).level⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
