module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
public import Mathlib.FieldTheory.Galois.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Twist

/-!
# The residual image for E (of conductor 389) and F₁

Full GL₂, all primes. Also two consequences for F₁: torsion-freeness over
abelian extensions, and nonemptiness of a key Chebotarev condition.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.P6.Three89 Function

namespace BSD.P8.Key

theorem surj_E (p : Nat.Primes) : Surjective (E.ρₙ p) := by
  exact untwisted p

theorem surj_F1 (p : Nat.Primes) : Surjective (F1.ρₙ p) := by
  exact surjective_F1 p (surj_E p)

/-- Also via Frobenius at eleven. -/
theorem surj_F1_five : Surjective (F1.ρₙ 5) := by
  exact via_eleven

theorem torsionFree_F1 (L : Type) [Field L] [Algebra ℚ L] [IsAbelianGalois ℚ L] :
    IsAddTorsionFree (F1.pts L) := by
  exact torsionFree F1 surj_F1 L

theorem eligible_F1 (p : Nat.Primes) (m : ℕ) [NeZero m] :
    ∃ σ, cycMod ℚ m σ = 1 ∧ ∀ x, F1.ρₙ p σ x = x → x = 0 := by
  exact eligible F1 p (surj_F1 p) m

end BSD.P8.Key

end OAI.NumberTheory.BirchSwinnertonDyer
