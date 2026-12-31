module

public import OAI.ArithmeticGeometry.Langlands.FF.Theta

/-!
# Interpolation on the FF curve

Interface for a weak RR consequence used in Paper 7.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open B

/-- Interpolation and negative-section vanishing.

`d/n` encodes the weight/slope, here nonnegative. We work with
cyclic tuples of global sections over the plus annulus ring: represented
by `x` with `φ^n x = p^d x`; the coordinates are `φ^j x` for `0 ≤ j < n`.
Jets are specified on the unit circle modulo `t^J`. -/
class Interpolation [Theory] : Prop where
  lift {p : ℕ} [Fact p.Prime] {n d J : ℕ} (hn : 0 < n)
    {ι : Type} [Fintype ι]
    (deg : J * Fintype.card ι * n ≤ (Fintype.card ι + 1) * d)
    (R : ι → Bt p (Cp p) .unit) :
    ∃ x : Option ι → Bt p (Cp p) .allPlus, x ≠ 0 ∧
      (∀ i, (frob p _ ^ n) (x i) = p ^ d * x i) ∧
      ∀ i (j : ℕ), j < n → t p (Cp p) .unit ^ J ∣
        res p _ (Region.le_allPlus _) ((frob p _ ^ j) (x (some i))) -
          R i * res p _ (Region.le_allPlus _) ((frob p _ ^ j) (x none))
  vanishing {p : ℕ} [Fact p.Prime] {n d J : ℕ} (deg : d < J * n)
    (x : Bt p (Cp p) .allPlus)
    (eig : (frob p _ ^ n) x = p ^ d * x)
    (jet : ∀ j : ℕ, j < n → t p (Cp p) .unit ^ J ∣
      res p _ (Region.le_allPlus _) ((frob p _ ^ j) x)) :
    x = 0

end OAI.ArithmeticGeometry.Langlands.FF
