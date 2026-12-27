module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Input
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.BasicImpl.BasicImpl

/-!
# Cyclic conductor packets: elementary relations, Gauss sums and products
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character

open BSD.Common

variable {q : Nat.Primes} {n : ℕ} (χ : Character q n)
section

variable (A : AV ℚ)

/-- For application to nonvanishing. -/
theorem V_ne_iff :
    χ.V A.spec ≠ 0 ↔ ∀ z : ℂ, IsPrimitiveRoot z n → χ.L A.spec z ≠ 0 := by
  exact BasicImpl.V_ne_iff χ A

theorem theta_eq_zero {z : ℂ} (hz : z^n = 1) (hz' : z ≠ 1) :
    χ.theta A.spec z = 0 ↔ χ.L A.spec z = 0 := by
  exact BasicImpl.theta_eq_zero χ A hz hz'

/-- In dimension one the MS normalization V coincides with
the Gauss sum normalization, by pairing (or the quadratic Gauss sum
formula); no power-of-a-prime assumption. -/
theorem prod_theta (hn : 1 < n) (hA : A.dim = 1) :
    ∏ z ∈ primitiveRoots n ℂ, χ.theta A.spec z = χ.V A.spec := by
  exact BasicImpl.prod_theta χ A hn hA

end

variable (A : Abelian.Points ℚ)

theorem theta_lower {m : ℕ} (h : m ∣ n) {z : ℂ} (hz : z^m = 1) :
    (χ.lower h).theta A z = χ.theta A z := by
  exact BasicImpl.theta_lower χ A h hz

variable {χ A} in
theorem IsTheta.lower {m : ℕ} {Θ : Polynomial ℤ} (hΘ : χ.IsTheta A Θ) (h : m ∣ n) :
    (χ.lower h).IsTheta A Θ := by
  exact BasicImpl.IsTheta.lower hΘ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character
