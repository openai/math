module
public import OAI.NumberTheory.BSD.C04.Wall.GOp
public import OAI.NumberTheory.BSD.C04.WallExp
public import OAI.NumberTheory.BSD.C04.Herm.Split
public import Mathlib.Data.Rat.Star
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped GOp

/-- Nonnegative wall thickness. -/
abbrev Thick (R : Type*) [Zero R] [Preorder R] := {s : R // 0 ≤ s}

variable {ι R I : Type*} {C : Stage} [AddCommGroup I]

section
variable [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]

/-- A wall action on graded objects. -/
@[ext] structure WallAct (w : WallPos ι R →+ I) (X : I → C.Obj) where
  op : WallPos ι R → GOp X X
  deg (p) : (op p).deg = w p
  zero : op 0 = 1
  add (p q) : op (p + q) = op p * op q

attribute [simp] WallAct.deg WallAct.zero

namespace WallAct
variable {w : WallPos ι R →+ I} {X Y Z : I → C.Obj}
variable (D : WallAct w X)

instance : CoeFun (WallAct w X) (fun _ => WallPos ι R → GOp X X) := ⟨op⟩

theorem add' (p q) : D (p + q) = D q * D p := by rw [add_comm, D.add]

theorem commute (p q) : Commute (D p) (D q) := (D.add p q).symm.trans (D.add' p q)

theorem nsmul (n : ℕ) (p) : D (n • p) = D p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, D.add, ih, pow_succ]

/-- Action at a single wall and thickness. -/
def single (a : Wall ι) (s : Thick R) : GOp X X := D (WallPos.single a s)

@[simp] theorem deg_single (a s) : (D.single a s).deg = w (WallPos.single a s) :=
  D.deg _

@[simp] theorem single_zero (a) : D.single a 0 = 1 := by rw [single, map_zero, D.zero]

theorem single_add (a s t) : D.single a (s+t) = D.single a s * D.single a t := by
  simp only [single, map_add, D.add]

theorem single_commute (a s b t) : Commute (D.single a s) (D.single b t) := D.commute ..

theorem single_nsmul (a) (n : ℕ) (s) : D.single a (n • s) = D.single a s ^ n := by
  simp only [single, map_nsmul, D.nsmul]

theorem ext_single {D D' : WallAct w X} (h : ∀ a s, D.single a s = D'.single a s) :
    D = D' := by
  apply WallAct.ext
  funext p
  induction p using WallPos.induction with
  | zero => simp
  | single => exact h ..
  | add _ _ h₁ h₂ => rw [D.add, D'.add, h₁, h₂]

/-- Intertwining operator. -/
def Intertwine (E : WallAct w Y) (f : GOp X Y) : Prop :=
  ∀ p, f ∘g D p = E p ∘g f

theorem intertwine (p) : D.Intertwine D (D p) := fun q => D.commute p q

theorem intertwine_one : D.Intertwine D 1 := by simpa using D.intertwine 0

theorem intertwine_iff (f : GOp X X) : D.Intertwine D f ↔ ∀ p, Commute f (D p) := Iff.rfl

variable {D} {E : WallAct w Y} {f : GOp X Y}

theorem Intertwine.single (hf : D.Intertwine E f) (a s) :
    f ∘g D.single a s = E.single a s ∘g f := hf _

theorem intertwine_of_single (h : ∀ a s, f ∘g D.single a s = E.single a s ∘g f) :
    D.Intertwine E f := by
  intro p
  induction p using WallPos.induction with
  | zero => simp
  | single => exact h ..
  | add _ _ h₁ h₂ =>
      rw [D.add, E.add, GOp.mul_eq_comp, GOp.mul_eq_comp, ← GOp.assoc, h₁,
        GOp.assoc, h₂, GOp.assoc]

theorem Intertwine.comp {F : WallAct w Z} {g : GOp Y Z} (hg : E.Intertwine F g)
    (hf : D.Intertwine E f) : D.Intertwine F (g ∘g f) := by
  intro p
  rw [GOp.assoc, hf, ← GOp.assoc, hg, GOp.assoc]

theorem Intertwine.inv (hf : D.Intertwine E f) (hi : f.Iso) : E.Intertwine D hi.inv := by
  intro p
  apply hi.1.cancel
  rw [← GOp.assoc, hi.comp_inv, ← GOp.assoc, hf, GOp.assoc, hi.comp_inv,
    GOp.one_comp, GOp.comp_one]

theorem intertwine_lift {r : ∀ i, X i ⟶ₒ Y i} :
    D.Intertwine E (GOp.lift r) ↔
      ∀ p i j, r j ∘ₒ (D p).run i j = (E p).run i j ∘ₒ r i := by
  constructor
  · intro h p i j
    simpa using congrArg (fun g => g.run i j) (h p)
  · intro h p
    exact GOp.ext (by simp) (by funext i j; simp [h])

end WallAct
end

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Thick

/-- Rational thickness in an ordered field. -/
def cast (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Thick ℚ →+ Thick R where
  toFun s := ⟨s.val, Rat.cast_nonneg.mpr s.property⟩
  map_zero' := Subtype.ext (Rat.cast_zero)
  map_add' _ _ := Subtype.ext (Rat.cast_add ..)

@[simp] theorem val_cast (s : Thick ℚ) : (cast R s).val = s.val := rfl

@[simp] theorem cast_self (s : Thick ℚ) : cast ℚ s = s := Subtype.ext (Rat.cast_id ..)

end Thick

namespace WallAct

/-- Triangle inclusions at one grade and two axes, for all labels and thicknesses. -/
def TriangleAt {w : WallPos ι R →+ I} {X : I → C.Obj} (D : WallAct w X) (i : I) (y z : ι) : Prop :=
  ∀ (j : ℤ) (s t : Thick ℚ), 0 < s.val → s.val < 1/100 → 99/100 < t.val → t.val < 101/100 →
    (D.single ((Col.pair y z).wall 0) (Thick.cast R (s+t))).range i ≤
      (D.single ((Col.axis y).wall j) (Thick.cast R s)).range i ⊔
        (D.single ((Col.axis z).wall (-j)) (Thick.cast R t)).range i ∧
    (D.single ((Col.axis z).wall (-j)) (Thick.cast R (s+t))).range i ≤
      (D.single ((Col.axis y).wall j) (Thick.cast R s)).range i ⊔
        (D.single ((Col.pair y z).wall 0) (Thick.cast R t)).range i

end WallAct

variable [StarRing R] [TrivialStar R]

namespace WallAct
variable {X : Herm ι R → C.Obj} (D : WallAct WallPos.weight X)

def Triangle : Prop :=
  ∀ (A : Herm ι R) ⦃y z : ι⦄, y ≠ z → A.SplitFour y → A.SplitFour z → D.TriangleAt A y z

/-- Cover condition at target. -/
def CoverAt (a b : Wall ι) (A : Herm ι R) : Prop :=
  ∀ (s t : Thick R), (A - (s.val + t.val) • a.sq R).PD →
    (D.single a s).Cover (D.single b t) A

/-- Cover condition. -/
def Cover : Prop := ∀ ⦃a b⦄, Wall.Alt a b → ∀ A, D.CoverAt a b A

end WallAct

/-- A wall system on finite axes, with factor `c`.

Nonnegativity of `c` follows by taking width 1. In use, the algebra map to `ℝ` should
preserve order (e.g. `ℚ` or `ℝ`); it suffices to add `[StarOrderedRing R]`. -/
structure WallSys (ι : Type*) [Finite ι] (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] [Algebra R ℝ] (C : Stage) (c : ℝ) where
  obj : Herm ι R → C.Obj
  D : WallAct WallPos.weight obj
  vol (A) : (obj A).vol = c * algebraMap R ℝ A.delta
  cover : D.Cover

namespace WallSys
variable [Finite ι] [Algebra R ℝ] {c : ℝ}

abbrev Triangle (W : WallSys ι R C c) := W.D.Triangle

end WallSys
end OAI.NumberTheory.BSD
