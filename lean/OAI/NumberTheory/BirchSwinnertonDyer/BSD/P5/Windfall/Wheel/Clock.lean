module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Loop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units

/-! # Shape of the sensor calculation for a return -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul
open scoped SharedCat.Cut

section
variable {R : Type*} [Ring R]

/-- Coefficients starting at the constant term. -/
def hval (x : R) : List ℤ → R
  | [] => 0
  | n :: ns => n • (1 : R) + hval x ns * x

lemma hval_map {S : Type*} [Ring S] (f : R →+* S) (x) (ns) :
    f (hval x ns) = hval (f x) ns := by
  induction ns <;> simp_all only [hval,map_zero,map_add,map_zsmul,map_one,map_mul]

end

section
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Preadditive C] {X Y Z : T ⥤ C}

abbrev seq (x : Sat X Y 0) (y : Sat Y Z 0) : Sat X Z 0 :=
  (x.comp y).relax (zero_add _).le

def ringOut (x : Sat X X 0) : List ℤ → Sat X X 0
  | [] => 0
  | n :: ns => n • Sat.id X + seq x (ringOut x ns)

end

variable {R : Realization} [R.World] {ℓ : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}
variable {x y : I}

abbrev X (V : Primary) (x : I) (c : ℝ) := Wrd.ins (.plus V) x c
abbrev jump (V : Primary) (x : I) (f : Swoop) :=
  WOp.cutoff (.plus V) x f.c f.d

abbrev east (V : Primary) (x y : I) (f : Swoop) (U : Pole) :=
  WOp.tranSign (.plus V) y x f.H f.d (revCut f.E) false U

abbrev west (V : Primary) (x y : I) (f : Swoop) (U : Pole) :=
  WOp.tranSign (.plus V) x y f.c f.H f.G true U

/-- Use the operation on this slot and remove an invertible fee. -/
structure Quote {u v : Wrd I} (o : WOp u v) (z : Sat (S.slot u ps) (S.slot v ps) 0)
    (d : Cut (STw ℓ I)) : Prop where
  admits : o.Admits S ps
  le : STw.ofTT ℓ o.cost ≤ d.val
  unit : QSlot.UnitCut (S.slot v ps) d
  eq : z.relax d.2 = (o.eval S ps).relax le

/-- Coefficients annihilating arithmetic Frobenius to the return power. -/
def Matches (V : Coeff) (p : Nat.Primes) (n : ℕ) (a : List ℤ) : Prop :=
  ∀ ℓ : Nat.Primes, p ≠ ℓ → hval (V.act ℓ ((ratPlace p).arithFrob ^ n)) a = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
