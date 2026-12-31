module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Torsion degree at a place

Paper 2 `fc:O7:decomposition`, residual length and additivity (API).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith}

/-- Total torsion degree at a place; in global degree units
(not divided by weight). -/
def Place.total (v : Place R) (X : R.C) : ℝ :=
  ⨆ t, R.deg (v.reduce (-t) 0 X)

/-- Remaining torsion degree outside a family of coprime places. -/
def residual {ι : Type} (v : ι → Place R) (X : R.C) : ℝ :=
  R.deg X - ∑' i, (v i).total X

class TotalKit (R : Arith) : Prop where
  isBoundedSize_deg : IsBoundedSize R.deg
  isBoundedSize_total (v : Place R) : IsBoundedSize v.total
  deg_reduce_le (v : Place R) (a b) (X : R.C) [IsTorsion X] :
    R.deg (v.reduce a b X) ≤ v.total X
  total_eq_deg (v : Place R) {X : R.C} (h : v.IsLocal X) :
    v.total X = R.deg X
  total_add_le_deg {v w : Place R} (h : v.Coprime w) (X : R.C) [IsTorsion X] :
    v.total X + w.total X ≤ R.deg X
  summable_total {ι : Type} {v : ι → Place R}
    (h : Pairwise (fun i j => (v i).Coprime (v j))) (X : R.C) [IsTorsion X] :
    Summable (fun i => (v i).total X)
  isBoundedSize_residual {ι : Type} {v : ι → Place R}
    (h : Pairwise (fun i j => (v i).Coprime (v j))) : IsBoundedSize (residual v)

export TotalKit (isBoundedSize_deg summable_total isBoundedSize_residual)

namespace Place
export TotalKit (isBoundedSize_total deg_reduce_le total_eq_deg total_add_le_deg)
end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
