module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Expr
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Fractions with radial gaps: data

Internal seam used for constructing packet algebras by vanishing tests.
A denominator clears costs, both algebraically and geometrically.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

/-- The denominator situation used twice, once in SE
and once to get enough bits in the unital packet algebra.

One can think of R as recording a limit of finite problems. Numerators live
there. A numerator with denominator dⁿ represents an element of the desired
test algebra with a radial band and a pole context.
A clearance shift `shift` acts on the transverse bounds of a numerator when
multiplying by the denominator; there is no radial shift.

Here, unlike our eventual output, upper and lower radial pieces may overlap
even at a positive cut (because they can both include the boundary).
We arrange this ambiguity to disappear on term numerators by enforcing
a gap at each cut. This is done economically since it suffices to treat any
finite number of requests before taking a limit.

A set of labels σ is used for the variables assigned in a test.
The geometry C is the box or pole context lattice. -/
structure PreSolution (R C T σ : Type) [CommRing R] where
  d : R
  shift : C
  cut : ℝ → R →+ R
  above : ℝ → AddSubgroup R
  below : ℝ → AddSubgroup R
  box : C → AddSubgroup R
  atom : T → R
  var : σ → R

namespace PreSolution

variable {R C T σ : Type} [CommRing R]

@[expose]
def numer (s : PreSolution R C T σ) : Term T σ → R :=
  Term.numer s.d (fun t => s.cut t) s.atom s.var

end PreSolution

variable {R C T σ : Type} [CommRing R]

structure PreSolution.Valid [AddCommGroup C] [Lattice C]
    (s : PreSolution R C T σ) (B : T → C) (E : Set (Word T)) : Prop where
  sq : ∀ x : R, x * x = 0 → x = 0
  above_zero : ∀ x, x ∈ s.above 0
  above_anti : ∀ {a b}, 0 ≤ a → a ≤ b → s.above b ≤ s.above a
  below_mono : ∀ {a b}, 0 ≤ a → a ≤ b → s.below a ≤ s.below b
  box_mono : Monotone s.box
  box_inter : ∀ {p q x}, x ∈ s.box p → x ∈ s.box q → x ∈ s.box (p ⊓ q)

  above_mul : ∀ {a b x y}, 0 ≤ a → 0 ≤ b → x ∈ s.above a → y ∈ s.above b →
    x * y ∈ s.above (a+b)
  below_mul : ∀ {a b x y}, 0 ≤ a → 0 ≤ b → x ∈ s.below a → y ∈ s.below b →
    x * y ∈ s.below (a+b)
  box_mul : ∀ {p q x y}, x ∈ s.box p → y ∈ s.box q → x * y ∈ s.box (p+q)

  cut_nonpos : ∀ {b}, b ≤ 0 → ∀ x, s.cut b x = 0
  cut_lo : ∀ {b}, 0 < b → ∀ x, s.cut b x ∈ s.below b
  cut_hi : ∀ {b}, 0 < b → ∀ x, x - s.cut b x ∈ s.above b
  cut_box : ∀ b {p x}, x ∈ s.box p → s.cut b x ∈ s.box p

  d_lo : s.d ∈ s.below 0
  d_box : s.d ∈ s.box s.shift
  atom_lo : ∀ t, s.atom t ∈ s.below 0
  atom_box : ∀ t, s.atom t ∈ s.box (B t + s.shift)
  equation : ∀ p ∈ E, Word.numer s.d s.atom p = 0

  -- Gaps for terms
  clear_cut : ∀ {b}, 0 < b → ∀ t k, s.cut b (s.d ^ k * s.numer t) =
    s.d ^ k * s.cut b (s.numer t)
  on_lo : ∀ {b}, 0 < b → ∀ t k, s.d ^ k * s.numer t ∈ s.below b →
    s.cut b (s.d ^ k * s.numer t) = s.d ^ k * s.numer t
  on_hi : ∀ {b}, 0 < b → ∀ t k, s.d ^ k * s.numer t ∈ s.above b →
    s.cut b (s.d ^ k * s.numer t) = 0

variable {ι : Type}

/-- Positive rectangle in spectral space. Over each transverse axis i
the coordinate y_i satisfies y_i ≤ x_i, -y_i ≤ z_i.
Empty budgets allowed. -/
structure Rect (ι : Type) where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  le : lo ≤ hi
  box : ι → ℝ × ℝ

/-- Packet mass (used only for nonzero number of axes). -/
@[expose] noncomputable def Rect.mass [Fintype ι] (P : Rect ι) : ℝ :=
  let d := Fintype.card ι
  ((P.lo ^ d)⁻¹ - (P.hi ^ d)⁻¹) / d *
    ∏ i, max ((P.box i).1 + (P.box i).2) 0

/-- A numerator with denominator dⁿ lies in a shifted packet. -/
@[expose]
def PreSolution.In [AddCommGroup C] (s : PreSolution R C T σ) (n : ℕ) (a b : ℝ) (p : C)
    (x : R) : Prop :=
  x ∈ s.above a ∧ x ∈ s.below b ∧ x ∈ s.box (p + n • s.shift)

/-- SE test interface: if the total input price dominates total target price,
then there is a successful pre-solution. Applied for finite E. -/
@[expose]
def HasSpectralTests [Fintype ι] (B : T → ι → ℝ × ℝ) (E : Set (Word T)) : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ]
    (P : σ → Rect ι) (Q : τ → Rect ι) (terms : τ → Term T σ),
    (∑ j, (Q j).mass) < ∑ i, (P i).mass →
    ∃ (R : Type) (_ : CommRing R) (s : PreSolution R (ι → ℝ × ℝ) T σ),
      s.Valid B E ∧
      (∀ i, s.In 1 (P i).lo (P i).hi (P i).box (s.var i)) ∧
      (∀ j k, s.In (k + (terms j).weight) (Q j).lo (Q j).hi (Q j).box
          (s.d ^ k * s.numer (terms j)) → s.d ^ k * s.numer (terms j) = 0) ∧
      (∃ i, s.d * s.var i ≠ 0) ∧
      (∀ p i, (p i).1 + (p i).2 < 0 → ∀ x, x ∈ s.box p → x = 0) ∧
      ∀ i, (s.shift i).1 + (s.shift i).2 = 0

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
