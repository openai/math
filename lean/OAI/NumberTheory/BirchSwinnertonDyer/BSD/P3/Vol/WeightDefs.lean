module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cost


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol

variable {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {X Y : ∀ i, C i}

/-- Weights in a system where costs and the allowed log-radius slack
use an auxiliary scale `T` as unit; same as `Weight` if `T ≤ 1`.
The parameter `u` is dimensionless (already divided by the scale);
`w` is not scaled. -/
def ScaledWeight (u T w : ι → ℝ) (F : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ P : Growth, ∀ i, ∀ h : ℝ, 1 ≤ h →
    ocost (F i) (w i + scale (T i) * P (|u i| + h)) ≤
      ENNReal.ofReal (Real.exp (-(scale (T i) * h)))

/-- Operator weight bound. At any cost `exp(-h)`, one may impose the
log radius `w` on the unit ball, up to a polynomial in `h` and the
parameter `u`. The same polynomial must work for the entire family. -/
abbrev Weight (u w : ι → ℝ) (F : ∀ i, X i ⟶ Y i) : Prop :=
  ScaledWeight u (fun _ => 0) w F

/-- Use this to directly access the scale-free definition. -/
theorem weight_iff {u w : ι → ℝ} {F : ∀ i, X i ⟶ Y i} :
    Weight u w F ↔
      ∃ P : Growth, ∀ i, ∀ h : ℝ, 1 ≤ h →
        ocost (F i) (w i + P (|u i| + h)) ≤ ENNReal.ofReal (Real.exp (-h)) := by
  simp only [Weight, ScaledWeight, scale_zero, one_mul]

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
