module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl.Collision
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl.Accumulation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Impl.Shadow


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank
open Matrix Submodule Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Group G]
  (ρ : G →* Matrix ι ι ℤ_[2])

/-- Rationality of the common kernel of translates. -/
theorem rationality (e : ι → ℤ) (C : ℕ)
    (cmp : ∀ (u : ℕ) (s : Schedule), ∃ D > C + u,
      Compare ρ s D (ShortScores s D C u e))
    (x : ι → ℚ_[2]) (hx : Dead ρ e x) :
    x ∈ span ℚ_[2]
      {y | Dead ρ e y ∧ ∃ z : ι → ℚ, y = fun i ↦ (z i : ℚ_[2])} := by
  exact Impl.rationality ρ e C cmp x hx

/-- The translates do not span. -/
theorem no_spanning (e : ι → ℤ) (j : ι)
    (s : Schedule) (D l : ℕ) (hl : 0 < l) (hle : l ≤ D)
    (δ : ℝ) (small : 2 * (Fintype.card ι : ℝ) * δ < 1)
    (cmp : Compare ρ s D (ExtraScores s D l δ e j)) :
    ∃ x ≠ 0, Dead ρ e x := by
  exact Impl.no_spanning ρ e j s D l hl hle δ small cmp

/-- A fixed vector off the dummy axis. -/
theorem shadow (v : ι)
    (axis : ∀ g i, ρ g v i = (1 : Matrix ι ι ℤ_[2]) v i ∧ ρ g i v = (1 : Matrix ι ι ℤ_[2]) i v)
    (four : ∀ g i j, 4 ∣ (ρ g - 1) i j)
    (s : Schedule) (D a b : ℕ) (ha : 0 < a) (ab : a ≤ b) (hb : b < D)
    (F : ℕ → Fan ι)
    (fits : ∀ᶠ n in s.u, (F n).Fits v ((b-a) * s.m n))
    (cmp : Compare ρ s D (PairScores s D a b v F)) :
    ∃ z : L ι, z ≠ 0 ∧ z v = 0 ∧ ∀ g, ρ g *ᵥ z = z := by
  exact Impl.shadow ρ v axis four s D a b ha ab hb F fits cmp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank
