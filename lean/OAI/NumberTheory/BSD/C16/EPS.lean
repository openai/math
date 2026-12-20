module

public import OAI.NumberTheory.BSD.Statement
public import OAI.NumberTheory.BSD.C16.Pts

/-!
# The independent points assertion

The core new assertion `EPS` (independent points at positive *exact*
order) does not take the upper rank bound as a premise. To specialize
it to all `m`, we use the existing `EllipticRank` result that the
order is finite.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD

/-- Points independent modulo torsion from order at least `m`. -/
def PointsStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        HasPoints E.toAffine.Point m

class EPS : Prop where
  exact_order : ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∀ a : ℕ, 0 < a → analyticOrderAt L 1 = (a : ℕ∞) →
        HasPoints E.toAffine.Point a

theorem EPS.points (h : EPS) (u : EllipticRank.Upper) : PointsStatement := by
  intro E hE L hL m hm
  obtain ⟨a, ha, _⟩ := ((u E hE).2 L hL).2
  have hpts : HasPoints E.toAffine.Point a := by
    rcases Nat.eq_zero_or_pos a with hz | hp
    · rw [hz]
      exact HasPoints.zero _
    exact h.exact_order E hE L hL a hp ha
  rw [ha] at hm
  exact hpts.mono (by exact_mod_cast hm)

theorem EPS.lower (h : EPS) (u : EllipticRank.Upper) : Lower :=
  fun E hE L hL m hm => (h.points u E hE L hL m hm).le_rank

end OAI.NumberTheory.BSD
