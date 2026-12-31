module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# Three-legged arrays

For Paper I separation/existence, arrays with three legs called row, bath label,
columns. Columns carry real scores.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

/-- A three-legged array with scores at its column leg. -/
@[ext]
structure Tri (F R B C : Type) where
  mat : Matrix (R × B) C F
  score : C → ℝ

namespace Tri
variable {F R B C R' B' C' : Type}

open scoped Classical BigOperators

/-- Scalar extension (or more generally entrywise). -/
def map {L : Type} (X : Tri F R B C) (f : F → L) : Tri L R B C where
  mat := X.mat.map f
  score := X.score

/-- Score increment. -/
def bump (X : Tri F R B C) (h : C → ℝ) : Tri F R B C where
  mat := X.mat
  score c := X.score c + h c

/-- Uniform score increment. -/
def shift (X : Tri F R B C) (d : ℝ) : Tri F R B C :=
  X.bump (fun _ => d)

/-- Permute indices independently at all three legs (indices move along given equivalences). -/
def reindex (X : Tri F R B C) (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') :
    Tri F R' B' C' where
  mat := Matrix.of fun p j => X.mat (r.symm p.1, b.symm p.2) (c.symm j)
  score j := X.score (c.symm j)

/-- Concatenate columns. -/
def cat (X : Tri F R B C) (Y : Tri F R B C') : Tri F R B (C ⊕ C') where
  mat := Matrix.of fun p => Sum.elim (X.mat p) (Y.mat p)
  score := Sum.elim X.score Y.score

variable [CommSemiring F]

/-- Origin: all standard basis vectors at score zero. -/
def base (F : Type) [CommSemiring F] (R B : Type) : Tri F R B (R × B) where
  mat := Matrix.of fun p q => if p = q then 1 else 0
  score _ := 0

/-- Matrix acting on rows. -/
def row [Fintype R] (X : Tri F R B C) (M : Matrix R' R F) : Tri F R' B C where
  mat := Matrix.of fun p j => ∑ i, M p.1 i * X.mat (i,p.2) j
  score := X.score

/-- Tensor product. -/
def prod (X : Tri F R B C) (Y : Tri F R' B' C') :
    Tri F (R × R') (B × B') (C × C') where
  mat := Matrix.of fun p j => X.mat (p.1.1,p.2.1) j.1 * Y.mat (p.1.2,p.2.2) j.2
  score j := X.score j.1 + Y.score j.2

/-- Tensor power. -/
def pow (X : Tri F R B C) (I : Type) [Fintype I] :
    Tri F (I → R) (I → B) (I → C) where
  mat := Matrix.of fun p j => ∏ i, X.mat (p.1 i,p.2 i) (j i)
  score j := ∑ i, X.score (j i)

/-- Active direct sum: tag blocks at both row and column leg but not bath. -/
def pair (X : Tri F R B C) (Y : Tri F R' B C') :
    Tri F (R ⊕ R') B (C ⊕ C') where
  mat := Matrix.of fun p j =>
    Sum.elim (fun i => Sum.elim (X.mat (i,p.2)) (fun _ => 0) j)
      (fun i => Sum.elim (fun _ => 0) (Y.mat (i,p.2)) j) p.1
  score := Sum.elim X.score Y.score

/-- Multiple copies in active direct sum, allowing a different permutation of bath
labels on each copy; i.e. column and row tags both get the copy index. -/
def copies {S : Type} (X : Tri F R B C) (e : S → B ≃ B') :
    Tri F (S × R) B' (S × C) where
  mat := Matrix.of fun p j =>
    if p.1.1 = j.1 then X.mat (p.1.2,(e p.1.1).symm p.2) j.2 else 0
  score j := X.score j.2

/-- Repeated identical copies. -/
def reps (X : Tri F R B C) (S : Type) :
    Tri F (S × R) B (S × C) :=
  X.copies (fun _ => .refl _)

/-- Row-concise (row flattening full rank, positive): condition for finite raw volume.
Given in witness form, a right inverse column for each row. -/
def Sound [Fintype B] [Fintype C] (X : Tri F R B C) : Prop :=
  Nonempty R ∧
  ∀ i : R, ∃ a : B → C → F, ∀ r : R,
    ∑ b, ∑ c, X.mat (r,b) c * a b c = if r = i then 1 else 0

end Tri
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
