module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Slot
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Quote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Quote

/-!
# Opening the job API for moment calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Common Patch Esis.Param

theorem Job.permits_iff {E : EC ℚ} {p : Nat.Primes} {t : Style} {B M D c d : ℕ}
    {R : Type} [CommRing R] [NeZero B] [NeZero D] [TopologicalSpace R] [Algebra ℤ_[p] R]
    {j : Job E p t B M D c d} {P : Pin E} {χ : Γ →* R} {z} :
    j.Permits P χ z ↔ j.Fellow P χ z := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
