module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Caliber
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Reed: specifying the Gauss data by literal tests

We spell out the normalization condition: the limiting determinant
is specified using actual homogeneous polynomials, tested on products
of discs. We assume shortenings and subobjects/co-lengths as
data; we don't assume operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter Topology

namespace BSDSpec.Timepiece.Reed

/-! ## Disc geometry -/

variable {K : Type} [NormedField K]

/-- Point with affine coordinate z in one of the two charts. -/
def vec (rev : Bool) (z : K) : K × K := if rev then (1, z) else (z, 1)

def Center.vector (a : Center K) := vec a.rev a.z

/-- Test in the given local chart. -/
def Ball.disc (p : Nat.Primes) (b : Ball K) :=
  {z | (↑b.depth : WithTop ℝ) ≤ val p (z - b.center.z)}

/-- Chordal valuation. -/
def chord (p : Nat.Primes) (a b : Center K) :=
  val p (a.vector.1 * b.vector.2 - a.vector.2 * b.vector.1)

/-- Length of shared path from the root. -/
def contact (p : Nat.Primes) (a b : Ball K) :=
  (min (↑(min a.depth b.depth)) (chord p a.center b.center)).untopD 0

/-- Ends below this node in the rooted disc tree (all presentations of the points). -/
def Ball.points (p : Nat.Primes) (a : Ball K) :=
  {x | (↑a.depth : WithTop ℝ) ≤ chord p a.center x}

/-! ## Multihomogeneous degree box -/

variable {M I : Type}

/-- Coefficient indices. -/
abbrev Box (n : I → ℕ) := (i : I) → Fin (n i + 1)

variable [Fintype I]

open Classical in
/-- Evaluation by the homogeneous formula. -/
def eval {n : I → ℕ} (x : I → K × K) (f : Box n → K) : K :=
  ∑ j : Box n, f j * ∏ i, (x i).1 ^ (j i).val * (x i).2 ^ (n i - (j i).val)

/-- Valuation threshold on the product of discs. -/
def OnProduct (p : Nat.Primes) (B : I → Ball K) (cost : ℝ) {n : I → ℕ}
    (f : Box n → K) : Prop :=
  ∀ z : I → K, (∀ i, z i ∈ (B i).disc p) →
    (↑cost : WithTop ℝ) ≤ val p (eval (fun i => vec (B i).center.rev (z i)) f)

/-! ## Determinant model -/

/-- Scaling parameter and degrees. -/
structure Scale (I : Type) where
  k : ℝ
  pos : 0 < k
  n : I → ℕ

/-- Strict intersection: integral coefficients, and passing all tests,
with thresholds scaled and rounded up as in the Gauss data. -/
def lattice (p : Nat.Primes) (a : I → M) (F : Finset (Test K M)) (σ : Scale I) :
    Set (Box σ.n → K) :=
  {f | (∀ j, ‖f j‖ ≤ 1) ∧ ∀ T ∈ F,
    OnProduct p (T.balls ∘ a) (⌈σ.k * T.cost⌉ : ℤ) f}

open Classical in
/-- Costs for full rank matrices of columns from Λ.
We use the infimum of these costs as determinant valuation. -/
def detCosts (p : Nat.Primes) (σ : Scale I) (Λ : Set (Box σ.n → K)) : Set ℝ :=
  {r | ∃ A : Matrix (Box σ.n) (Box σ.n) K,
    (∀ j, (fun i => A i j) ∈ Λ) ∧ val p A.det = (r : ℝ)}

variable {C : Type 1} [SmallCategory C] [Abelian C]
  {p : Nat.Primes} {L : Levels} {len : C → ℝ} {W : Windows p len L}

/-- **Input hypotheses** on marker tests. For strict intersections for
which duration suffices, co-lengths are given by determinant limits, one
common ultrafilter per finite frame of markers. -/
structure Gauss (S : Stack K M W) : Prop where
  wide : Wide S.width Set.univ
  cut (T : Test K M) (h : T.Rational) : IsCut S T
  tail (i d) : S.cut i (.tail d) = W.tail i d
  lengths (I : Type) [Fintype I] (a : I → M) (ha : Function.Injective a) :
    ∃ U : Ultrafilter (Scale I),
      Tendsto Scale.k U.toFilter atTop ∧
      (∀ j, Tendsto (fun σ : Scale I => (σ.n j : ℝ) / σ.k) U.toFilter (𝓝 (S.width (a j)))) ∧
      ∀ F : Finset (Test K M), (∀ T ∈ F, T.Rational ∧ T.On a) →
        ∀ i : L.Index, (∀ T ∈ F, T.cost ≤ i.dur) →
        Tendsto (fun σ =>
            W.weight * i.m * (sInf (detCosts p σ (lattice p a F σ)) /
              (σ.k * Nat.card (Box σ.n))))
          U.toFilter (𝓝 (colen len (S.strict i F)))

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
