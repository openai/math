module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol

/-- A uniform operator weight bound for entire series. For each `c`
(the log radius of a test disk about zero) it is a weight bound on
the scaled coefficients. The parameter for a coefficient adjoins
`ell n` for its degree; this can be removed, since we can test on
a strictly larger disk. -/
def EWeight {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)] [∀ i, Preadditive (C i)]
    [∀ i, CostCat (C i)] {X Y : ∀ i, C i}
    (u w : ι → ℝ) (F : ∀ i, Series (X i) (Y i)) : Prop :=
  ∀ c : ℝ, Weight (fun i : ι × ℕ => |u i.1| + ell i.2)
    (fun i => w i.1 - c * i.2) (fun i => F i.1 i.2)

/-- A (tame) entire series. -/
def IsEntire {C : Type*} [Category C] [Preadditive C] [CostCat C] {X Y : C}
    (f : Series X Y) : Prop :=
  ∀ c : ℝ, Weight (fun n : ℕ => ell n) (fun n => -(c * n)) (fun n => f n)

/-- Wrapper: same objects as `C`, morphisms entire series. -/
structure Entire (C : Type*) where
  of ::
  base : C

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
