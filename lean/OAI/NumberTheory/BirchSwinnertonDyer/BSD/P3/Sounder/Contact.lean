module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ContactDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TowerStamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Both


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2
open scoped ENNReal NNReal


variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)
variable {i j : I}
variable [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]

theorem cleanContact (p : Nat.Primes) (ij : Twins i j) :
    CleanContact S p ij := by
  exact S.cleanContact_impl p ij

theorem shiftContact {p : Nat.Primes} (ij : Twins i j)
    {L : WindowActions p (TowerEnd X [window p i 1])}
    {R : WindowActions p (TowerEnd X [window p j 1])}
    (hL : L.Laws) (hR : R.Laws)
    (tL : L.TowerStamp 1 Q) (tR : R.TowerStamp 1 Q) :
    ShiftContact S p ij (L.map (pairL X p i j)) (R.map (pairR X p i j)) := by
  exact S.shiftContact_impl hR tR ij hL tL

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder
