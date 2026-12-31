module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidTotal

/-!
# Loss on a quotient

The cokernel of the map from the source bundle to the quotient by a cut in the
target. For a generically bijective map on quotients (`QIso`) it is torsion,
computes the change in quotient degree, and composes additively even in local
lengths.

API class `Bundle.HaveQLoss`. Uses `TotalKit` in the consequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
variable {R : Arith}

/-- Degree left after removing a rational cut. -/
def coDeg (B : R.Bundle) (Y : B.Cut) : ℝ :=
  B.deg - (B.d Y).toReal

/-- Rationals and generic quotient isomorphism along an integral arrow. -/
structure QIso (A B : R.Bundle) (f : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) : Prop where
  src : A.Rational X
  tgt : B.Rational Y
  pull : (A.map B f).pull Y = X
  range : (A.map B f).range ⊔ Y = ⊤

/-- Loss object. -/
def qLoss (B : R.Bundle) {A : R.C} (f : Mor A B.obj) (Y : B.Cut) : R.C :=
  (f.range ⊔ B.sat Y).quot

/-- Concentration of all loss. -/
def LossAt (B : R.Bundle) (v : R.Place) {A : R.C} (f : Mor A B.obj) (Y : B.Cut) : Prop :=
  v.total (B.qLoss f Y) = R.deg (B.qLoss f Y)

class HaveQLoss (R : Arith) : Prop where
  torsion {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y) : IsTorsion (B.qLoss f Y)
  degree {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y) : R.deg (B.qLoss f Y) = B.coDeg Y - A.coDeg X
  pull_sat {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y) : f.pull (B.sat Y) = A.sat X
  zero_iff {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y) : R.deg (B.qLoss f Y) = 0 ↔ f.range ⊔ B.sat Y = ⊤
  trans {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y)
    {C : R.Bundle} {g : Mor B.obj C.obj} {Z : C.Cut} (h' : B.QIso C g Y Z) :
    A.QIso C (f ≫ₐ g) X Z
  loss_add {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y)
    {C : R.Bundle} {g : Mor B.obj C.obj} {Z : C.Cut} (h' : B.QIso C g Y Z)
    {l : R.C → ℝ} (hl : IsTorsionSize l) :
    l (C.qLoss (f ≫ₐ g) Z) = l (B.qLoss f Y) + l (C.qLoss g Z)
  mono {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y)
    {l : R.C → ℝ} (hl : IsTorsionSize l) {Y' : B.Cut} (hy : B.Rational Y') (hle : Y ≤ Y') :
    l (B.qLoss f Y') ≤ l (B.qLoss f Y)
  bip {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y)
    {C D : R.Bundle} {g : Mor C.obj D.obj} {X' : C.Cut} {Y' : D.Cut}
    (h' : C.QIso D g X' Y') :
    (A.bip C).QIso (B.bip D) (_root_.OAI.NumberTheory.Langlands.bip.map f g) (X.prod X') (Y.prod Y')
  loss_bip {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y)
    {C D : R.Bundle} {g : Mor C.obj D.obj} {X' : C.Cut} {Y' : D.Cut}
    (h' : C.QIso D g X' Y')
    {l : R.C → ℝ} (hl : IsTorsionSize l) :
    l ((B.bip D).qLoss (_root_.OAI.NumberTheory.Langlands.bip.map f g) (Y.prod Y')) =
      l (B.qLoss f Y) + l (D.qLoss g Y')
  tensor {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y) (C : R.Bundle) :
    (C.tensor A).QIso (C.tensor B) ((tLeft C.obj).map f)
      ((tLeft C.gen).sub X) ((tLeft C.gen).sub Y)
  loss_tensor {A B : R.Bundle} {f : Mor A.obj B.obj} {X : A.Cut} {Y : B.Cut}
    (h : A.QIso B f X Y)
    {l : R.C → ℝ} (hl : IsTorsionSize l) (C : R.Bundle) :
    l ((C.tensor B).qLoss ((tLeft C.obj).map f) ((tLeft C.gen).sub Y)) =
      C.rank * l (B.qLoss f Y)

namespace QIso

export HaveQLoss (torsion degree pull_sat zero_iff trans loss_add mono
  bip loss_bip tensor loss_tensor)

variable [HaveQLoss R] [TotalKit R]
variable {A B C D : R.Bundle} {X : A.Cut} {Y : B.Cut} {Z : C.Cut} {W : D.Cut}
variable {f : Mor A.obj B.obj} {g : Mor C.obj D.obj} {v w : R.Place}

theorem total_bounds (h : A.QIso B f X Y) (v : R.Place) :
    0 ≤ v.total (B.qLoss f Y) ∧ v.total (B.qLoss f Y) ≤ R.deg (B.qLoss f Y) :=
  letI := h.torsion
  ⟨v.isBoundedSize_total.nonneg _, v.isBoundedSize_total.le_deg _⟩

theorem lossAt_of_quot (h : A.QIso B f X Y) (hv : B.LossAt v f Y)
    {X' : A.Cut} {Y' : B.Cut} (h' : A.QIso B f X' Y') (hle : Y ≤ Y') :
    B.LossAt v f Y' := by
  have hm := h.mono (isBoundedSize_residual (v := fun _ : Unit => v)
    (fun _ _ hn => (hn (Subsingleton.elim ..)).elim)).toIsTorsionSize h'.tgt hle
  simp [residual] at hm
  unfold LossAt at *
  exact le_antisymm (h'.total_bounds v).2 (by linarith)

theorem disjoint (h : A.QIso B f X Y) (hw : B.LossAt w f Y) (hv : v.Coprime w) :
    v.total (B.qLoss f Y) = 0 := by
  have := h.torsion
  unfold LossAt at hw
  linarith [(h.total_bounds v).1, Place.total_add_le_deg hv (B.qLoss f Y)]

theorem lossAt_bip (hf : A.QIso B f X Y) (hg : C.QIso D g Z W)
    (hf' : B.LossAt v f Y) (hg' : D.LossAt v g W) :
    (B.bip D).LossAt v (_root_.OAI.NumberTheory.Langlands.bip.map f g) (Y.prod W) := by
  rw [LossAt, hf.loss_bip hg v.isBoundedSize_total.toIsTorsionSize,
    hf.loss_bip hg isBoundedSize_deg.toIsTorsionSize]
  exact congrArg₂ _ hf' hg'

theorem lossAt_tensor (hf : A.QIso B f X Y) (hf' : B.LossAt v f Y) (C : R.Bundle) :
    (C.tensor B).LossAt v ((tLeft C.obj).map f) ((tLeft C.gen).sub Y) := by
  rw [LossAt, hf.loss_tensor v.isBoundedSize_total.toIsTorsionSize,
    hf.loss_tensor isBoundedSize_deg.toIsTorsionSize]
  exact congrArg _ hf'

variable {i : Mor A.obj C.obj} {j : Mor B.obj D.obj}

theorem total_square (hf : A.QIso B f X Y) (hg : C.QIso D g Z W)
    (hi : A.QIso C i X Z) (hj : B.QIso D j Y W)
    (comm : f ≫ₐ j = i ≫ₐ g) (v : R.Place) :
    v.total (B.qLoss f Y) + v.total (D.qLoss j W) =
      v.total (C.qLoss i Z) + v.total (D.qLoss g W) := by
  rw [← hf.loss_add hj v.isBoundedSize_total.toIsTorsionSize,
    ← hi.loss_add hg v.isBoundedSize_total.toIsTorsionSize, comm]

/-- Parallel transport of a degree increment using a coprime auxiliary radix. -/
theorem coDeg_square (hf : A.QIso B f X Y) (hg : C.QIso D g Z W)
    (hi : A.QIso C i X Z) (hj : B.QIso D j Y W)
    (comm : f ≫ₐ j = i ≫ₐ g) (hw : v.Coprime w)
    (lf : B.LossAt v f Y) (lg : D.LossAt v g W)
    (li : C.LossAt w i Z) (lj : D.LossAt w j W) :
    B.coDeg Y - A.coDeg X = D.coDeg W - C.coDeg Z := by
  unfold LossAt at lf lg
  have h := hf.total_square hg hi hj comm v
  rwa [hj.disjoint lj hw, hi.disjoint li hw, lf, lg, add_zero, zero_add,
    hf.degree, hg.degree] at h

/-- Transport concentration of loss from the outer horizontal edges to the inner.

```
         f,f'
   A  ---------> B
  i|             |j
   v    g,g'     v
   C ----------> D
```

If the g degree increment is large enough and both g losses concentrated at
(respectively) the principal and auxiliary prime, then f has concentrated loss
at the principal prime too.
-/
theorem lossAt_square (hf : A.QIso B f X Y) (hg : C.QIso D g Z W)
    {f' : Mor A.obj B.obj} {g' : Mor C.obj D.obj}
    (hf' : A.QIso B f' X Y) (hg' : C.QIso D g' Z W)
    (hi : A.QIso C i X Z) (hj : B.QIso D j Y W)
    (comm : f ≫ₐ j = i ≫ₐ g) (comm' : f' ≫ₐ j = i ≫ₐ g')
    (hw : v.Coprime w)
    (lg : D.LossAt v g W) (lg' : D.LossAt w g' W)
    (hdeg : B.coDeg Y - A.coDeg X ≤ D.coDeg W - C.coDeg Z) :
    B.LossAt v f Y := by
  unfold LossAt at lg
  refine le_antisymm (hf.total_bounds v).2 ?_
  rw [hf.degree]
  linarith only [hg.degree, hdeg, lg, (hf'.total_bounds v).1,
    hf.total_square hg hi hj comm v, hf'.total_square hg' hi hj comm' v, hg'.disjoint lg' hw]

end QIso

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
