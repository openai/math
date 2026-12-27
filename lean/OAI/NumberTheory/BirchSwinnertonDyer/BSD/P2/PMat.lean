module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2

variable {I : Type*} [Finite I] [LinearOrder I]
variable {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category* P] [Preadditive P]

structure IsPMat (r : RayData I W T) (X : Sh I T (Obj P)) : Prop extends r.IsSheaf X where
  conc_high : r.ConcentratedHigh (RΓ X)
  repr_high : ∀ᶠ d in r.high, (reps P).essImage ((Γ X).obj d)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
