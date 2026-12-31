module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLoss

/-!
# Comparing loss along parallel arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith}

/-- At v, difference between losses along two parallel arrows. -/
def diffLoss (B : R.Bundle) {A : R.C} (v : R.Place) (f g : Mor A B.obj) (Y : B.Cut) : ℝ :=
  v.total (B.qLoss f Y) - v.total (B.qLoss g Y)

namespace QIso

variable [HaveQLoss R] [TotalKit R]
variable {A B C D : R.Bundle} {X : A.Cut} {Y : B.Cut} {Z : C.Cut} {W : D.Cut}
variable {f f' : Mor A.obj B.obj} {g g' : Mor C.obj D.obj}
variable (h : A.QIso B f X Y) (h' : A.QIso B f' X Y)
variable (k : C.QIso D g Z W) (k' : C.QIso D g' Z W)
include h h'

theorem of_diff {v : R.Place}
    (e : B.coDeg Y - A.coDeg X ≤ B.diffLoss v f f' Y) :
    B.LossAt v f Y :=
  le_antisymm (h.total_bounds v).2
    (h.degree.le.trans (e.trans (sub_le_self _ (h'.total_bounds v).1)))

include k k'

theorem diff_square {i : Mor A.obj C.obj} {j : Mor B.obj D.obj}
    (hi : A.QIso C i X Z) (hj : B.QIso D j Y W)
    (comm : f ≫ₐ j = i ≫ₐ g) (comm' : f' ≫ₐ j = i ≫ₐ g') (v : R.Place) :
    B.diffLoss v f f' Y = D.diffLoss v g g' W := by
  unfold diffLoss
  linarith only [h.total_square k hi hj comm v, h'.total_square k' hi hj comm' v]

theorem diff_bip (v : R.Place) :
    (B.bip D).diffLoss v (bip.map f g) (bip.map f' g') (Y.prod W) =
      B.diffLoss v f f' Y + D.diffLoss v g g' W := by
  unfold diffLoss
  rw [h.loss_bip k v.isBoundedSize_total.toIsTorsionSize,
    h'.loss_bip k' v.isBoundedSize_total.toIsTorsionSize]
  abel

end QIso
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
