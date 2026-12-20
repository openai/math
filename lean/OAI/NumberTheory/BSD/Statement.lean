module
public import OAI.NumberTheory.EllipticRank.Statement

/-!
# The rank form of Birch and Swinnerton-Dyer over the rationals

The point group, Euler factors at all primes and entire continuation come from
the frozen EllipticRank statement. Both ranks are compared with a finite natural
number. In particular no conversion can turn an infinite order into zero.
-/

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD

/-- The rank identity, including existence and uniqueness of the L-function. -/
def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃! L : ℂ → ℂ, EllipticRank.IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        EllipticRank.pointRank E = (a : Cardinal)

/-- A sufficient form of the new direction on the same curve and L-function. -/
def Lower : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ EllipticRank.pointRank E

end OAI.NumberTheory.BSD
