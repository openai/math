module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Budget
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

inductive Mold : Type
| one
| block
| atom (g : ℕ) (n : ℕ → ℕ) (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) KB)
| add (X Y : Mold)
| mul (X Y : Mold)

namespace Mold
open scoped Kronecker
open Filter Budget

instance : One Mold := ⟨one⟩
instance : Add Mold := ⟨add⟩
instance : Mul Mold := ⟨mul⟩

def grade : Mold → ℕ :=
  Mold.rec 0 1 (fun g _ _ => g) (fun _ _ g _ => g) (fun _ _ g h => g + h)

/-- Coordinate indices. -/
@[instance_reducible] def ix : Mold → ℕ → Type :=
  Mold.rec
    (fun _ => Unit)
    (fun D => Fin (D ^ 2))
    (fun _ n _ D => Fin (n D))
    (fun _ _ X Y D => X D ⊕ Y D)
    (fun _ _ X Y D => X D × Y D)

instance (X : Mold) (D : ℕ) : Fintype (X.ix D) :=
  Mold.rec (motive := fun Y => Fintype (Y.ix D))
    (inferInstanceAs (Fintype Unit))
    (inferInstanceAs (Fintype (Fin _)))
    (fun _ _ _ => inferInstanceAs (Fintype (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D × Z.ix D))) X

instance (X : Mold) (D : ℕ) : DecidableEq (X.ix D) :=
  Mold.rec (motive := fun Y => DecidableEq (Y.ix D))
    (inferInstanceAs (DecidableEq Unit))
    (inferInstanceAs (DecidableEq (Fin _)))
    (fun _ _ _ => inferInstanceAs (DecidableEq (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D × Z.ix D))) X

/-- Matrices (no validity assumed), target on rows. -/
abbrev Mat (X Y : Mold) := (D : ℕ) → Matrix (Y.ix D) (X.ix D) KB

/-- Identity (projector). -/
def id : (X : Mold) → X.Mat X :=
  Mold.rec (fun _ => 1) (fun _ => 1) (fun _ _ e => e)
    (fun _ _ e f D => Matrix.fromBlocks (e D) 0 0 (f D))
    (fun _ _ e f D => e D ⊗ₖ f D)

variable {X Y Z T : Mold}

namespace Mat

def comp (B : Y.Mat Z) (A : X.Mat Y) : X.Mat Z := fun D => B D * A D

def ten (A : X.Mat Y) (B : Z.Mat T) : (X * Z).Mat (Y * T) :=
  fun D => A D ⊗ₖ B D

def pair (A : X.Mat Y) (B : X.Mat Z) : X.Mat (Y+Z) :=
  fun D => Matrix.fromRows (A D) (B D)

def copair (A : X.Mat Z) (B : Y.Mat Z) : (X+Y).Mat Z :=
  fun D => Matrix.fromCols (A D) (B D)

/-- Postcompose source projector with permutation of coordinates. -/
def perm (e : (D : ℕ) → X.ix D ≃ Y.ix D) : X.Mat Y :=
  fun D => (X.id D).submatrix (e D).symm _root_.id

end Mat

def fst (X Y : Mold) : (X+Y).Mat X := X.id.copair 0
def snd (X Y : Mold) : (X+Y).Mat Y := Mat.copair 0 Y.id
def inl (X Y : Mold) : X.Mat (X+Y) := X.id.pair 0
def inr (X Y : Mold) : Y.Mat (X+Y) := Mat.pair 0 Y.id

def swap (X Y : Mold) : (X*Y).Mat (Y*X) :=
  Mat.perm fun _ => Equiv.prodComm _ _

def lunit (X : Mold) : (1*X).Mat X :=
  Mat.perm fun _ => Equiv.punitProd _

def runit (X : Mold) : (X*1).Mat X :=
  Mat.perm fun _ => Equiv.prodPUnit _

def assoc (X Y Z : Mold) : (X*Y*Z).Mat (X*(Y*Z)) :=
  Mat.perm fun _ => Equiv.prodAssoc _ _ _

def num (x : ℕ → KB) : Mat 1 1 :=
  fun D => Matrix.of fun _ _ => x D

/-- Atom size bound. -/
def Fits (k : ℕ) (n : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ D in divFilter, n D ≤ C * (D^2)^k

/-- Primitive domain. -/
def Basic : Mold → Prop :=
  Mold.rec True True (fun _ _ _ => False)
    (fun X Y h k => h ∧ k ∧ X.grade = Y.grade)
    (fun _ _ h k => h ∧ k)

def Good (g : Ground) : Mold → Prop :=
  Mold.rec True True
    (fun k n e => Fits k n ∧ Based g (entries e) ∧ Pays 0 (entries e) ∧
      ∀ᶠ D in divFilter, e D * e D = e D)
    (fun X Y h k => h ∧ k ∧ X.grade = Y.grade)
    (fun _ _ h k => h ∧ k)

/-- Matrix on the primitive domain with integral entries and finite fee. -/
structure Mat.Prim (g : Ground) (A : X.Mat Y) : Prop where
  src : X.Basic
  tgt : Y.Basic
  grade : X.grade = Y.grade
  based : Based g (entries A)
  integral : ∀ᶠ D in divFilter, ∀ i j, IsIntegral ℤ (A D i j)
  paid : ∃ h : ℝ, Pays (h • Bill.atRP none) (entries A)

/-- General matrix on good molds, not subject to any fee condition yet. -/
structure Mat.Good (g : Ground) (A : X.Mat Y) : Prop where
  src : X.Good g
  tgt : Y.Good g
  grade : X.grade = Y.grade
  based : Based g (entries A)
  left : ∀ᶠ D in divFilter, Y.id D * A D = A D
  right : ∀ᶠ D in divFilter, A D * X.id D = A D

/-- Global matrix domain. -/
structure Mat.Global (g : Ground) (A : X.Mat Y) : Prop extends A.Good g where
  paid : ∃ d, Pays d (entries A)

def Mat.rate (A : X.Mat Y) (D : ℕ) : ℝ :=
  ((A D).rank : ℝ) / dsq D ^ X.grade

/-- Atom with unit projector. -/
@[instance_reducible] def plain (k : ℕ) (n : ℕ → ℕ) : Mold :=
  atom k n (fun _ => 1)

@[simp] lemma one_eq : Mold.one = 1 := rfl
@[simp] lemma add_eq : add X Y = X + Y := rfl
@[simp] lemma mul_eq : mul X Y = X * Y := rfl

@[simp] lemma grade_one : (1 : Mold).grade = 0 := rfl
@[simp] lemma grade_block : block.grade = 1 := rfl
@[simp] lemma grade_atom (k n e) : (atom k n e).grade = k := rfl
@[simp] lemma grade_plain (k n) : (plain k n).grade = k := rfl
@[simp] lemma grade_add : (X+Y).grade = X.grade := rfl
@[simp] lemma grade_mul : (X*Y).grade = X.grade + Y.grade := rfl

@[simp] lemma basic_one : Basic 1 := trivial
@[simp] lemma basic_block : block.Basic := trivial
@[simp] lemma basic_atom (k n e) : ¬ (atom k n e).Basic := not_false
@[simp] lemma basic_add : (X+Y).Basic ↔ X.Basic ∧ Y.Basic ∧ X.grade = Y.grade := Iff.rfl
@[simp] lemma basic_mul : (X*Y).Basic ↔ X.Basic ∧ Y.Basic := Iff.rfl

variable {g : Ground}

@[simp] lemma good_one : Good g 1 := trivial
@[simp] lemma good_block : block.Good g := trivial

lemma good_atom (k n e) :
    (atom k n e).Good g ↔
    Fits k n ∧ Based g (entries e) ∧ Pays 0 (entries e) ∧
    ∀ᶠ D in divFilter, e D * e D = e D := Iff.rfl

@[simp] lemma good_add : (X+Y).Good g ↔ X.Good g ∧ Y.Good g ∧ X.grade = Y.grade := Iff.rfl
@[simp] lemma good_mul : (X*Y).Good g ↔ X.Good g ∧ Y.Good g := Iff.rfl

lemma Basic.add (h : X.Basic) (k : Y.Basic) (d : X.grade = Y.grade) :
    (X+Y).Basic := ⟨h,k,d⟩
lemma Basic.mul (h : X.Basic) (k : Y.Basic) : (X*Y).Basic := ⟨h,k⟩

lemma Good.add (h : X.Good g) (k : Y.Good g) (d : X.grade = Y.grade) :
    (X+Y).Good g := ⟨h,k,d⟩
lemma Good.mul (h : X.Good g) (k : Y.Good g) : (X*Y).Good g := ⟨h,k⟩

end Mold
end OAI.NumberTheory.BSD.RADCOM
