module

public import OAI.NumberTheory.Langlands.ED.Pencil

/-!
# Euler polynomials

We complexify widths: a polynomial on Hermitian widths is equivalently
a polynomial on the complex space of arbitrary matrices. This makes
separate holomorphic-row and antiholomorphic-row differentiation convenient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

/-- A polynomial function on a complex vector space, generated from linear forms. -/
inductive Poly {E : Type*} [AddCommGroup E] [Module ℂ E] : (E → ℂ) → Prop
| const (z : ℂ) : Poly (fun _ => z)
| linear (f : E →ₗ[ℂ] ℂ) : Poly (fun x => f x)
| add {f g : E → ℂ} : Poly f → Poly g → Poly (fun x => f x + g x)
| mul {f g : E → ℂ} : Poly f → Poly g → Poly (fun x => f x * g x)

variable {d : Type}

/-- The direction `yᴴ x` (x and y row vectors). -/
def dir (x y : d → ℂ) : Matrix d d ℂ := Matrix.vecMulVec (star y) x

/-- Polynomial and affine on all rank-one lines. -/
structure Rect (P : Matrix d d ℂ → ℂ) : Prop where
  poly : Poly P
  aff : ∀ W x y (t : ℂ), P (W + t • dir x y) = P W + t * (P (W + dir x y) - P W)

/-- Unit difference in a rank-one direction.

On a polynomial satisfying `Rect`, this also computes the corresponding
directional derivative, linear in x and conjugate-linear in y.
-/
def dxy (x y : d → ℂ) (P : Matrix d d ℂ → ℂ) (W : Matrix d d ℂ) : ℂ :=
  P (W + dir x y) - P W

/-- Open upper domain: nonempty, upward closed, every point strictly dominates
some other point. -/
structure Upper (D : Set (Width d)) : Prop where
  nonempty : D.Nonempty
  up : ∀ ⦃W V⦄, W ∈ D → Width.Nonneg (V - W) → V ∈ D
  down : ∀ ⦃W⦄, W ∈ D → ∃ V ∈ D, Width.Positive (W - V)

variable [Division] [Fintype d] {C : Ac}

/-- Additive on short exact sequences. -/
def AdditiveFor (T : Target C) (f : C → ℝ) : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃i : Mor X Y⦄ ⦃p : Mor Y Z⦄, T.short i p → f Y = f X + f Z

/-- An Euler polynomial agrees with the values on its specified actual widths. -/
structure IsEuler (f : C → ℝ) (D : Set (Width d)) (A : Diagram d C)
    (P : Matrix d d ℂ → ℂ) : Prop extends Rect P where
  agrees : ∀ W ∈ D, P W.complex.val = f (A W)

/-- Euler polynomial for an additive invariant and a pencil module.

This will be used on open upper domains, where such a polynomial is unique.
-/
def euler (f : C → ℝ) (D : Set (Width d)) (A : Diagram d C) : Matrix d d ℂ → ℂ := by
  classical
  exact if h : ∃ P, IsEuler f D A P then h.choose else 0

end OAI.NumberTheory.Langlands.ED
