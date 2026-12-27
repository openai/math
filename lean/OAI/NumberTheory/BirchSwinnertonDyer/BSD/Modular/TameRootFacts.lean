module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Cyclotomic inputs for fundamental characters
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
open scoped LocalNorm
open BSD.Common

variable {q : Nat.Primes}

lemma cycMod_Iq {m : ℕ} [NeZero m] (hm : ¬ q.val ∣ m)
    {σ : Gq q} (hσ : σ ∈ Iq q) : cycMod ℚ_[q] m σ = 1 := by
  exact cycMod_localInertia (norm_nat_one (ratPlace q) hm) hσ

lemma norm_inertia_fixed (x : AlgebraicClosure ℚ_[q]) (hx : ∀ σ ∈ Iq q, σ x = x) :
    ∃ y : ℚ_[q], ‖x‖ = ‖y‖ := by
  exact exists_norm_eq_of_inertia_fixed x hx

lemma norm_one_sub_root {ζ : AlgebraicClosure ℚ_[q]} (hζ : IsPrimitiveRoot ζ q.val) :
    ‖1 - ζ‖ ^ (q.val - 1) = ‖(q.val : AlgebraicClosure ℚ_[q])‖ := by
  simpa [Nat.totient_prime q.2] using norm_one_sub_primitive q.val 0 (ζ := ζ) (by simpa using hζ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
