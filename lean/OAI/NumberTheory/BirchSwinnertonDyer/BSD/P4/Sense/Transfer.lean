module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScalarProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ordinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Sense
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Kronecker.KronBiAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maps

/-!
# Parameters for sensor transport
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

abbrev ref (_ : Sense R p I) : RefinedPole p := ordinary _ R.ref

/-- Coefficient reduction. -/
abbrev redOver {n} (h : n ≤ S.n) : S.P ⥤ (S.withN n).P :=
  (R.refine p).redOver h S.B.s

/-- Support enlargement. -/
abbrev enlarge (h : S.B.s ⊆ B.s) : S.P ⥤ (S.withB B).P :=
  RawOver.enlarge (((R.refine p).palettePlus S.n).mono h)

/-- External product. -/
abbrev tensor {e : I ↪ K} {f : J ↪ K}
    (h : S.B.Sub e C) (k : B.Sub f C) (hd : Disjoint S.B.s B.s) :
    BiAdd S.P (S.withB B).P (S.withB C).P :=
  (((R.refine p).palettePlus S.n).kron ⟨h.subset, k.subset, hd⟩).biAdd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
