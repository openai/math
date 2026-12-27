module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.DiscrimImpl.DiscrimImpl

/-!
# Root discriminant bound for levels
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level

open NumberField Filter

theorem unram_iff_not_dvd_discr {F : Level} {p : Nat.Primes} :
    F.Unram p ↔ ¬ (p : ℤ) ∣ discr F := by
  exact DiscrimImpl.unram_iff_not_dvd_discr

theorem unram_iff_ramificationIdx {F : Level} (v : FPlace F) :
    F.Unram v.p ↔ v.ramificationIdx ℚ = 1 := by
  exact DiscrimImpl.unram_iff_ramificationIdx v

theorem eventually_unram (F : Level) : ∀ᶠ p in cofinite, F.Unram p := by
  exact DiscrimImpl.eventually_unram F

theorem logRootDisc_le (F : Level) (S : Finset Nat.Primes) (h : ∀ p ∉ S, F.Unram p) :
    F.logRootDisc ≤ (∑ p ∈ S, Real.log (p : ℝ)) + Real.log (Module.finrank ℚ F) := by
  exact DiscrimImpl.logRootDisc_le F S h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level
