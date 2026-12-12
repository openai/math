module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Split bundle data for the relative projective line

Used in generation (§G; plans Gen CurveDetection, LineCohomology) and in the
Birkhoff-Grothendieck/logarithmic construction. Uses release
`OAI.NumberTheory.Transcendence.Shared.Matrix.Shift` (+ conventions of Curves Cover frame).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

/-- Degree ≤ (signed bound). -/
def Deg {A : Type*} [Semiring A] (p : A[X]) (d : ℤ) : Prop :=
  ∀ i : ℕ, d < i → p.coeff i = 0

/-- Data on a relative projective line over parameter base with ring A.
Conventions:

* The adapted basis e on the finite line is related to a split basis
  f by f = e S(z). Filtration steps in e given by some indices κ.
* Split degrees δ: basis at infinity given by columns z^{δᵢ} fᵢ.
* Adapted basis on reciprocal line y=1/z given by split basis at
  infinity times T(y).
* In split basis: connection matrices num/g for puncture denominator g.
  Variables indexed Option ι, with none for z and some for the base.
* Also in split basis: pairing matrix h Q for some divisor h.

Raw data: does not include A derivations, g, h, κ or any conditions.
-/
@[ext]
structure SplitBundle (A ι n : Type) [CommRing A] [DecidableEq n] [Fintype n] where
  δ : n → ℤ
  S : GL n A[X]
  T : GL n A[X]
  num : Option ι → Matrix n n A[X]
  Q : GL n A[X]

namespace SplitBundle

variable {A ι n R : Type} [CommRing A] [DecidableEq n] [Fintype n] [CommRing R]
variable (K : SplitBundle A ι n)

/-- Base change on matrix data (doesn't change connection variables). -/
def map (φ : A →+* R) : SplitBundle R ι n where
  δ := K.δ
  S := GeneralLinearGroup.map (mapRingHom φ) K.S
  T := GeneralLinearGroup.map (mapRingHom φ) K.T
  num a := (K.num a).map (mapRingHom φ)
  Q := GeneralLinearGroup.map (mapRingHom φ) K.Q

/-- Infinity adapted columns in finite adapted basis. -/
def transition (p : A →+* R) (z : Rˣ) : GL n R :=
  GeneralLinearGroup.map (eval₂RingHom p z.val) K.S *
  gradeUnit K.δ z *
  GeneralLinearGroup.map (eval₂RingHom p (z⁻¹).val) K.T

/-- Adapted filtrations match. -/
def Adapted (κ : n → ℤ) : Prop :=
  ∀ {B : Type} [CommRing B] (p : A →+* B) (z : Bˣ),
    ShiftGE κ κ 0 (K.transition p z).val

/-- Infinity weight computation uses z.num_z + g diag(δ + r). -/
def topNum (g : A[X]) (r : A) : Matrix n n A[X] :=
  (X : A[X]) • K.num none + g • diagonal (fun i ↦ C ((K.δ i : A) + r))

/-- Connection regularity at infinity, scalar residue r (with
coordinate 1/z). Here d should be deg g. -/
structure NumDeg (g : A[X]) (d : ℤ) (r : A) : Prop where
  top (i j : n) : Deg (K.topNum g r i j) (d - 1 + K.δ i - K.δ j)
  base (a : ι) (i j : n) : Deg (K.num (some a) i j) (d + K.δ i - K.δ j)

/-- At infinity Q perfect times y^c.
Used with c = deg h + (pairing vanishing order 0 or 1). -/
structure QDeg (c : ℤ) : Prop where
  deg (i j : n) : Deg (K.Q.val i j) (-c - K.δ i - K.δ j)
  inv (i j : n) : Deg ((K.Q⁻¹).val i j) (c + K.δ i + K.δ j)

/-- Finite log condition (used away from collisions). Given
derivatives of g and a polynomial lift M of the residue. -/
def Log (g : A[X]) (dg : Option ι → A[X]) (M : Matrix n n A[X]) : Prop :=
  ∀ a i j, g ∣ (K.num a - dg a • M) i j
