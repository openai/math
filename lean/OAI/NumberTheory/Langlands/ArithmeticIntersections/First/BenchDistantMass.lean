module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DistantGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws

/-! # Distant-gap law for any box that fits -/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

variable {o : OrdFrame} {T : PlaceTower}
def Machine.DistantMass (M : Machine o T) : Prop :=
  ∀ (n : ℕ) (m : o.Axes) (W : o.Width) (v : FinPlace (T.K n))
    (Q : (M.ar n).Room (M.shift n) v (tape (T.K n) m W))
    (b c : Bin (T.K n)) (j : ℤ) (α : ℝ),
    0 < m.ρ → b.profile.mass ≤ W.w → 0 < j →
    c.x = b.x + j * logPrime v.p → c.ℓ = b.ℓ → c.h = b.h →
    0 < α → α ≤ b.h * Real.exp b.x * Price.coeff v j b.g c.g →
    let D := M.reed (T.K n) m W
    let x := Q.prism.send ((D.ramp b.profile).scale α)
    let y := Q.prism.send ((D.ramp c.profile).scale α)
    gap x y = gap y x ∧
      v.toPlace.weight * gap x y ≤ m.ρ * b.ω * b.fee (M.C (T.K n)) W.w

class DistantMassAPI : Prop where
  mass {o : OrdFrame} {T : PlaceTower} {M : Machine o T} : M.Medium → M.DistantMass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
