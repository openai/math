module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.AmbientMap
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Local-lattice exact evaluator interface

Suppose at some local lattice we have a complex and a map to it from
ambient cochains (after exact amplification). The complex must extend to
an exact procedure at all local lattice coefficients, the map natural.
This interface lets us use such an extension – e.g., lift the prescribed
column through another complex – without additional details (though
ultimately the procedure is raw Laurent recurrence itself).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Strict
open Common

/-- Extension of an evaluation to all local lattices. -/
structure Sortie {H G : Type}
    [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
    {A : Type*} [Category* A] [Abelian A] {p : Nat.Primes}
    (φ : ModuleCat.{0} ℤ_[p] ⥤ A) [φ.Additive]
    (ι : H →ₜ* G) (M : LRep p H) (Z : CochainComplex A ℤ)
    (z : (φ.mapHomologicalComplex _).obj (M.obj.ambient ι) ⟶ Z) where
  F : LRep p H ⥤ CochainComplex A ℤ
  ses {L N P : LRep p H} {f : L ⟶ N} {g : N ⟶ P} :
    CRep.StrictSES f.hom g.hom → IsSES (F.map f) (F.map g)
  ev (N : LRep p H) : (φ.mapHomologicalComplex _).obj (N.obj.ambient ι) ⟶ F.obj N
  natural {L N : LRep p H} (f : L ⟶ N) :
    (φ.mapHomologicalComplex _).map (f.hom.ambient ι) ≫ ev N = ev L ≫ F.map f
  e : Z ≅ F.obj M
  comm : z ≫ e.hom = ev M

end BSD.P4.Strict

end OAI.NumberTheory.BirchSwinnertonDyer
