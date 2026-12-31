module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Rate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs

/-!
# The constraint residual

We expose high-order estimates near a low-regularity base point.
Throughout, Λ denotes the cosmological constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false

@[expose] public section

noncomputable section

open PDE
open scoped Matrix

/-- Modified constraint map in raw (metric, second form) variables. -/
def Res (Λ : ℝ) (v : Pair) : Source := fun x =>
  (-(fst v x).det * (Coord.ham (fst v) (snd v) x - 2 * Λ),
    (fst v x)⁻¹ *ᵥ Coord.mom (fst v) (snd v) x)

theorem res_zero (Λ : ℝ) {v : Pair} (hv : Valid v) (x : V 3) :
    Res Λ v x = 0 ↔ Coord.ham (fst v) (snd v) x = 2 * Λ ∧ Coord.mom (fst v) (snd v) x = 0 := by
  have hu : IsUnit (fst v x) := (hv.2 x).isUnit
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hm := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hu)
  rw [Res]
  change (_, _) = ((0 : ℝ), (0 : V 3)) ↔ _
  rw [Prod.mk.injEq, mul_eq_zero_iff_left (neg_ne_zero.mpr hd), sub_eq_zero,
    hm.eq_iff' (Matrix.mulVec_zero _)]

/-- Bound and Lipschitz estimate for a map of data, on a ball about w
at the fixed low level 6. The estimate itself is at level m (input) and
the level specified by `ball` (output). Used for the change of variables. -/
structure Est {E : Type} [Sub E] (m : ℕ) (w : Pair) (δ : ℝ) (F : Pair → E)
    (ball : E → ℝ → Prop) (C : Rate) : Prop where
  bound {v : Pair} {p : ℝ} :
    IsSymm v → PairBall 6 (v - w) δ →
    PairBall m v p →
    ball (F v) (C p)
  lip {v v' : Pair} {p a : ℝ} :
    IsSymm v → IsSymm v' → PairBall 6 (v - w) δ → PairBall 6 (v' - w) δ →
    PairBall m v p → PairBall m v' p → PairBall m (v - v') a →
    ball (F v - F v') (C p * a)

/-- Estimates as above, with an additional real parameter. -/
structure EstΛ {E : Type} [Sub E] (m : ℕ) (Λ₀ : ℝ) (w : Pair) (δ : ℝ) (F : ℝ → Pair → E)
    (ball : E → ℝ → Prop) (C : Rate) : Prop where
  bound {Λ : ℝ} {v : Pair} {p : ℝ} :
    |Λ - Λ₀| ≤ δ → IsSymm v → PairBall 6 (v - w) δ →
    PairBall m v p →
    ball (F Λ v) (C p)
  lip {Λ Λ' : ℝ} {v v' : Pair} {p a : ℝ} :
    |Λ - Λ₀| ≤ δ → |Λ' - Λ₀| ≤ δ →
    IsSymm v → IsSymm v' → PairBall 6 (v - w) δ → PairBall 6 (v' - w) δ →
    PairBall m v p → PairBall m v' p → |Λ - Λ'| ≤ a → PairBall m (v - v') a →
    ball (F Λ v - F Λ' v') (C p * a)

namespace Residual

class API : Prop where
  stable (w : Pair) (hw : Valid w) (h6 : ∃ b, PairBall 6 w b) :
    ∃ δ > 0, ∀ v, IsSymm v → PairBall 6 (v - w) δ → Valid v
  estimate (Λ₀ : ℝ) (w : Pair) (hw : Valid w) (h6 : ∃ b, PairBall 6 w b) :
    ∃ δ > 0, ∀ m : ℕ, 6 ≤ m → ∃ C : Rate, EstΛ (m + 1) Λ₀ w δ Res (HBall m) C
  /-- Convenience specialization at w. -/
  map_small (Λ₀ : ℝ) {m : ℕ} (hm : 6 ≤ m) {w : Pair} (hw : Valid w) {b : ℝ}
    (hb : PairBall (m + 1) w b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Λ v}, |Λ - Λ₀| ≤ δ → IsSymm v → PairBall (m + 1) (v - w) δ →
      HBall m (Res Λ v - Res Λ₀ w) ε
  regular (Λ : ℝ) {m : ℕ} (hm : 6 ≤ m) {w : Pair} (hw : Valid w) {b : ℝ}
    (hb : PairBall (m + 1) w b) : ∃ K, HBall m (Res Λ w) K

end Residual

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
