module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CharBound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD

open SharedCat

namespace SharedCat.CharBound

open P2

theorem obj {P : Type*} [Category* P] [Preadditive P]
    {n : ℕ} (h : CharBound P n) : CharBound (Obj P) n :=
  (h.additive _).additive _

section
open Log

variable {R : Type*} [Ring R] {n : ℕ}

theorem raw (h : (n : R) = 0) : CharBound (Raw R) n := by
  intro X
  apply Proj.Hom.ext_matrix
  ext i j
  let e : (X ⟶ X) →+ R := ⟨⟨fun f => f.matrix i j,rfl⟩,fun _ _ => rfl⟩
  change e (n • 𝟙 X) = (0 : R)
  rw [map_nsmul, nsmul_eq_mul, h, zero_mul]

theorem rawOver (h : (n : R) = 0) (S : Subring R) : CharBound (RawOver S) n :=
  (raw h).of_faithful (RawOver.forget _)

end

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Preadditive C] {n : ℕ}

variable {F G : T ⥤ C} {d : T}

theorem sat (h : CharBound C n) (f : Sat F G d) : n • f = 0 := by
  ext
  rw [Sat.nsmul_app, h.nsmul]
  rfl

end SharedCat.CharBound

namespace P4.Sense

open P2 P3
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} (S : Sense R p I)

theorem charBoundP : CharBound S.P (p.val ^ S.n : ℕ) :=
  .rawOver (R.Wmod_end_char _) _

theorem charBoundObj : CharBound (Obj S.P) (p.val ^ S.n : ℕ) :=
  S.charBoundP.obj

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]

theorem sat_nsmul {F G : T ⥤ C ⥤ Obj S.P} {d} (f : Sat F G d) :
    (p.val ^ S.n : ℕ) • f = 0 :=
  (S.charBoundObj.functor C).sat f

end P4.Sense

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
