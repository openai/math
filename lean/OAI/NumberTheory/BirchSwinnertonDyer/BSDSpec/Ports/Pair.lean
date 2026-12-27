module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Paired complexes and strict delay

This describes how the potential is presented: by a complex of pairs in
the entire propagator category. Pairing single objects into successive
degrees lets us isolate an endomorphism, called a pivot, in each degree.

We specify the delayed perturbations in the strong form of **positive-delay
polynomial moments**, rather than just growth over the complex plane. Use
`Jumps` below. Two notions of delay meet:

* the charged propagation penalty in depth;
* positive time support of Laplace transforms (in a polynomial-moment
  sense, see below), likewise in the interval of delays.

The `Reading` just calls this an actual complex after any additive
realization.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSDSpec.Ports
open Laurent


variable {P : Plaza} {L : Alphabet P} {B : Board L ℂ}

/-- A paired complex, by its block entries.

* Pair (`R i`) shared by degrees `i, i+1`
* Matrix of differential on degree `i+1`: in columns `(a i, b i)`,
  `(p (i+1), c (i+1))`
* Thus `p` are the pivots
* `aa`, etc.: differential squares to zero
-/
structure BPair (A : Type 1) [LargeCategory A] [Preadditive A] where
  R : ℤ → A
  a (i : ℤ) : R i ⟶ R (i+1)
  b (i : ℤ) : R i ⟶ R (i+1+1)
  c (i : ℤ) : R i ⟶ R (i+1)
  p (i : ℤ) : R i ⟶ R i
  aa (i : ℤ) : (a i ≫ a (i+1)) + (b i ≫ p (i+1+1)) = 0
  ab (i : ℤ) : (a i ≫ b (i+1)) + (b i ≫ c (i+1+1)) = 0
  pa (i : ℤ) : (p i ≫ a i) + (c i ≫ p (i+1)) = 0
  pb (i : ℤ) : (p i ≫ b i) + (c i ≫ c (i+1)) = 0

variable {D : Dock B}

/-- The resulting cochain complex in an abelian category, after applying
an additive functor to the pairs and blocks. -/
structure BPair.Reading {A : Type 1} [LargeCategory A] [Preadditive A]
    (Q : BPair A) {C : Type 1} [LargeCategory C] [Abelian C]
    (H : A ⥤ C) [H.Additive] where
  chain : CochainComplex C ℤ
  chart (i : ℤ) : chain.X (i+1) ≅ H.obj (Q.R i) ⊞ H.obj (Q.R (i+1))
  block (i : ℤ) :
    (chart i).inv ≫ chain.d (i+1) (i+1+1) ≫ (chart (i+1)).hom = biprod.desc
      (biprod.lift (H.map (Q.a i)) (H.map (Q.b i)))
      (biprod.lift (H.map (Q.p (i+1))) (H.map (Q.c (i+1))))

/-- In the entire depth category. -/
structure Pair (D : Dock B) extends BPair D.Obj

abbrev Pair.Reading (Q : Pair D) {C : Type 1} [LargeCategory C] [Abelian C]
    (H : D.Obj ⥤ C) [H.Additive] :=
  Q.toBPair.Reading H

/-- Same cohomology in any realization. -/
def Similar (Q R : Pair D) : Prop :=
  ∀ (C : Type 1) [LargeCategory C] [Abelian C] [HasLimits C]
    (H : D.Obj ⥤ C) [H.Additive] (q : Q.Reading H) (r : R.Reading H) (i : ℤ),
    Nonempty (q.chain.homology i ≅ r.chain.homology i)

namespace Dock
variable (D)

/-- Radius rank: total rank in coordinates within given absolute depth. -/
def width (X : D.Obj) (h : ℝ) : ℝ≥0∞ :=
  ∑' x, if |(D.depth X x : ℝ)| ≤ h then B.rank (D.slot X x) else 0

/-- Moment of one entry against a test polynomial. For an exponential
`exp(-tz)` times a constant, this would mean multiplying the constant by
the test polynomial at `t`. -/
def moment {X Y : D.Obj} (f : X ⟶ Y) (y : D.ι Y) (x : D.ι X) (p : Polynomial ℝ) :
    D.slot X x ⟶ D.slot Y y :=
  ∑ n ∈ Finset.range (p.natDegree + 1),
    ((p.coeff n * ((-1 : ℝ)^n * n.factorial) : ℝ) : ℂ) • D.entry f y x n

/-- Family tested with polynomials uniformly bounded on the delay interval. -/
structure Check (l r : ℝ) (X Y : ℤ → D.Obj) where
  i : ℤ
  x : D.ι (X i)
  y : D.ι (Y i)
  p : Polynomial ℝ
  bounded : ∀ t ∈ Set.Icc l r, |p.eval t| ≤ 1

/-- Uniform cost estimate on the moments of a block `f` (a family of matrices).
The charge is the same propagation penalty as for growth, at the given
interval and with rate budget polynomial in pair number. -/
def Delay (l r : ℝ) {X Y : ℤ → D.Obj} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ B.Weigh
    (fun t : D.Check l r X Y => |(t.i:ℝ)| + lg (D.depth _ t.x) +
      lg (D.depth _ t.y) + lg t.p.natDegree)
    (fun t => charge l r (Real.exp (C * (1 + lg t.i))) (D.depth _ t.x) (D.depth _ t.y))
    (fun t => D.moment (f t.i) t.y t.x t.p)

end Dock

/-- Positive-delay condition. Coordinates at any finite depth have
controlled counts; width linear in depth times exponentially decreasing in
pair number; all perturbations satisfy the positive-delay bound. -/
structure Pair.Jumps (Q : Pair D) : Prop where
  nonneg (i : ℤ) (x) : 0 ≤ D.depth (Q.R i) x
  zero (i : ℤ) (h : i ≤ 0) : IsZero (Q.R i)
  counts : SlowOver (fun p : ℤ × ℕ => |(p.1:ℝ)| + lg p.2) (fun p =>
    Nat.card {x // (D.depth (Q.R p.1) x).natAbs ≤ p.2})
  thin : ∃ M > 0, ∃ δ > 0, ∀ i h, 0 ≤ h →
    D.width (Q.R i) h ≤ ENNReal.ofReal
      (Real.exp (M * (1 + lg i) - δ * |(i:ℝ)|) * (1 + h))
  delay : ∃ r, 5 ≤ r ∧
    D.Delay 5 r Q.a ∧ D.Delay 5 r Q.b ∧ D.Delay 5 r Q.c ∧
    D.Delay 5 r (fun i => Q.p i - 𝟙 _)

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
