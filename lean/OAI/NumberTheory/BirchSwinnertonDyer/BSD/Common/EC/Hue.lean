module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich.Cohort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Embroidery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn

/-! Nonvanishing à la Rohrlich via primitive modular-form twists.
For a fixed auxiliary modulus, `rohrlich` gives nonvanishing at s = 1
uniformly over its characters twisted by any primitive character of
sufficiently high p-power conductor. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open Filter
variable (E : EC ℚ) (p : ℕ) [Fact p.Prime]

/-- For a prime p and positive natural d, consider all twists by products of a
Dirichlet character mod d with a high-conductor character at p. Then
all their central L-values are nonzero (with Dirichlet series coefficients
twisted literally by these products). Explicit character ξ for the product. -/
theorem rohrlich (d : ℕ) [NeZero d] :
    ∀ᶠ k : ℕ in atTop, ∀ (ψ : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ (p^k)),
      χ.IsPrimitive → ∀ (r : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r),
        (∀ n : ℕ, ξ n = ψ n * χ n) → E.hue ξ 1 ≠ 0 := by
  exact BSD.P6.Rohrlich.cohort E p d (fun _ _ _ _ σ h => E.hue_eq_zero σ.toRingHom h)

/-- High primitive twists. -/
theorem rohrlich_prime :
    ∀ᶠ k : ℕ in atTop, ∀ χ : DirichletCharacter ℂ (p^k),
      χ.IsPrimitive → E.hue χ 1 ≠ 0 := by
  filter_upwards [E.rohrlich p 1] with k hk χ hχ
  refine hk 1 χ hχ _ χ (fun n => ?_)
  rw [show (n : ZMod 1) = 1 from Subsingleton.elim .., map_one, one_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
