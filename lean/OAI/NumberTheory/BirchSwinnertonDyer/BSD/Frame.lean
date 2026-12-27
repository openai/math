module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Fixture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame

/-!
# Local frames in raw coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.Log.Columns

open Module P4.Graph

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {C : Type*} [Category* C] [Preadditive C] [Linear K C] {X Y : C}
    {ι : Type} [Fintype ι]

@[simps]
def onBasis (u : Columns K V X Y) (b : Basis ι K V) : Fixture ι X Y where
  col i := u.col (b i)
  row i := u.row (b.coord i)
  col_row_self i := by
    classical
    simp
  col_row_ne h := by
    classical
    simp [h]
  total := u.total b

end BSD.Log.Columns

namespace BSD.P4.Lambda

open Log Graph

variable {R : P2.Realization}

/-- On one and the same integral raw object, a coordinate system at infinity
and at each finite place. -/
@[ext] structure Frame (X : Raw R.A) (ι : Type) [Fintype ι] where
  arch : Fixture ι (Raw.unit R.A).real X.real
  fin (p : Nat.Primes) : Fixture ι ((Raw.unit R.A).finite p) (X.finite p)

variable {X : Raw R.A} {ι : Type} [Fintype ι]

structure Frame.Mild (f : Frame X ι) : Prop where
  col i y x : P3.Vol.Tame ((f.arch.col i).matrix y x)
  row i y x : P3.Vol.Tame ((f.arch.row i).matrix y x)

end BSD.P4.Lambda

end OAI.NumberTheory.BirchSwinnertonDyer
