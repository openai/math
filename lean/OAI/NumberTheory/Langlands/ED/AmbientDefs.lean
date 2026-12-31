module

public import OAI.NumberTheory.Langlands.ED.ProductDefs
public import OAI.NumberTheory.Langlands.ED.EulerDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.TensorScalar
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Ambient height space: definitions

The height space (Paper 2) can be constructed in any arithmetic bundle
category carrying the scalar action. When working with multiple levels,
we can therefore map all families to a common ambient category and take
closed subspaces there.

We index the height space by the raw scalar data; its correctness is to
be proved of course under suitable assumptions including the scalar laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Ac InnerProductSpace

/-- Raw scalar data on an arithmetic category. -/
abbrev Scalar (R : Arith) := K0 → Mor (tUnit R.C) (tUnit R.C)

variable {R : Arith}

namespace Scalar

/-- The scalar map respects ring operations. -/
structure Valid (s : Scalar R) : Prop where
  add : ∀ a b, s (a + b) = s a + s b
  mul : ∀ a b, s (a * b) = s a ≫ₐ s b
  one : s 1 = aid _

/-- Arithmetic bundles as target of families. -/
def target (s : Scalar R) : Target R.B where
  scalar a X := tScalar (s a) (R.obj X)
  short f g := ShortExactA (R.obj.map f) (R.obj.map g)

end Scalar

/-- Degree on R.B. -/
def bdeg (A : R.B) : ℝ := R.deg (R.obj A)

/-- Rank on R.B. -/
def brank (A : R.B) : ℝ := R.rank (R.gen A)

variable [Division] {d e : Type} [Fintype d] [Fintype e]

/-- Internal Gram entry of a family. Linear first convention.

We evaluate the complexified degree Euler polynomial to take the
increment in the `yᴴ x` direction. Thus for Gaussian-rational x,
even before substituting this row one has a precise expression for
the diagonal entry by actual degrees.
-/
def gram (A : Diagram d R.B) (x y : d → ℂ) : ℂ :=
  dxy x y (euler bdeg Set.univ A) 0 / brank (A 0)

/-- Extend a row by zeros on the right. -/
def leftRow {d e K : Type} [Zero K] (x : d → K) : d ⊕ e → K :=
  Sum.elim x 0

/-- Extend a row by zeros on the left. -/
def rightRow {d e K : Type} [Zero K] (y : e → K) : d ⊕ e → K :=
  Sum.elim 0 y

namespace Scalar

/-- An all-width family with positive base rank. -/
structure Horizontal (s : Scalar R) (A : Diagram d R.B) : Prop where
  pencil : IsPencil s.target Set.univ A
  pos : 0 < brank (A 0)

/-- Ambient height pairing (complex version, linear first). -/
def pair (s : Scalar R) (A : Diagram d R.B) (B : Diagram e R.B)
    (x : d → ℂ) (y : e → ℂ) : ℂ :=
  gram (cross s.target A B) (leftRow x) (rightRow y)

/-- Data of a Hilbert space with marks. -/
structure Space (R : Arith) where
  H : Type
  [normed : NormedAddCommGroup H]
  [ips : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  vec {d : Type} [Fintype d] : Diagram d R.B → (d → ℂ) →ₗ[ℂ] H

attribute [instance] Space.normed Space.ips Space.complete

/-- Characterization: inner products and density of unary marks. -/
structure IsHeight (s : Scalar R) (S : Space R) : Prop where
  inner_vec {d e : Type} [Fintype d] [Fintype e]
      {A : Diagram d R.B} {B : Diagram e R.B} :
    s.Horizontal A → s.Horizontal B →
    ∀ x y, ⟪S.vec B y, S.vec A x⟫_ℂ = s.pair A B x y
  dense : Dense {v | ∃ A : Diagram Unit R.B, s.Horizontal A ∧ v = S.vec A 1}

/-- Choose a height space when possible. -/
def space (s : Scalar R) : Space R := by
  classical
  exact if h : ∃ S, s.IsHeight S then h.choose else { H := ℂ, vec := fun _ => 0 }

/-- Ambient height space. -/
def H (s : Scalar R) : Type := s.space.H

instance (s : Scalar R) : NormedAddCommGroup s.H := s.space.normed
instance (s : Scalar R) : InnerProductSpace ℂ s.H := s.space.ips
instance (s : Scalar R) : CompleteSpace s.H := s.space.complete

/-- Height vectors. -/
def vec (s : Scalar R) (A : Diagram d R.B) : (d → ℂ) →ₗ[ℂ] s.H :=
  s.space.vec A

end Scalar

end OAI.NumberTheory.Langlands.ED
