module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass
public import Mathlib.Data.Matrix.Mul

/-!
# Oriented Gauss tests on products of discs

These are elementary rate tests underlying `tube`. In addition to ordinary
discs inside and outside the unit ball, we allow balls about zero of radius
bigger than one, read as Gauss valuations in reversed coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MvPolynomial

namespace BSD.P3.Jump

open BSD.Common.Hodge

/-- A disc read in a chosen orientation. -/
structure Disc (p : Nat.Primes) where
  rev : Bool
  c : Cp p
  r : ℝ
  e : ℝ
  integral : ‖c‖ ≤ 1
  nn : 0 ≤ r
  forward (h : rev = false) : e = 0
  backward (h : rev = true) : 0 ≤ e ∧
    ((valp p c = ↑e ∧ e < r) ∨ (↑r ≤ valp p c ∧ e = r))

variable {p : Nat.Primes} {ι : Type}

namespace Disc

def den (rev : Bool) (z : Cp p) : Cp p := if rev then z else 1
def num (rev : Bool) (c z : Cp p) : Cp p := if rev then 1-c*z else z-c

variable (d : Disc p)

/-- In forward coordinates this says `v(z-c) ≥ r`. In reversed coordinates:
if `v(c) = e < r`, a disc (outside the unit ball if e > 0);
if `r ≤ v(c)`, the full ball `v(z) ≥ -r`. -/
def region : Set (Cp p) :=
  {z | ↑(-d.e) ≤ valp p (den d.rev z) ∧
    ↑(d.r-d.e) ≤ valp p (num d.rev d.c z)}

/-- Alternative center sufficiently close to the specified one. -/
def Near (c : Cp p) : Prop := ↑d.r < valp p (c-d.c)
end Disc

def polydisc (D : ι → Disc p) : Set (ι → Cp p) :=
  {x | ∀ i, x i ∈ (D i).region}

@[ext] structure Gauss (p : Nat.Primes) (ι : Type) where
  disc : ι → Disc p
  b : ℝ

namespace Gauss

variable (g : Gauss p ι)

def rev (i : ι) : Bool := (g.disc i).rev

def q : Challenge p ι := (polydisc g.disc, g.b)

def lat (k : ℕ) : Mlat p ι where
  carrier := {f | ∀ x ∈ polydisc g.disc, ↑((k : ℝ) * g.b) ≤ valp p (eval x f)}
  zero_mem' := by simp
  add_mem' hf hg x hx := by
    rw [map_add]
    exact (le_min (hf x hx) (hg x hx)).trans ((valp p).map_add _ _)
  smul_mem' t f hf x hx := by
    change _ ≤ valp p (eval x (t.val • f))
    rw [smul_eq_C_mul, map_mul, eval_C, AddValuation.map_mul]
    exact le_add_of_nonneg_of_le ((valp_nonneg p).mpr t.property) (hf x hx)

/-- The price of the test in depth units. -/
def price [Fintype ι] (a : ι → Marker.Ori) : ℝ :=
  g.b + ∑ i, (a i).aperture * (g.disc i).e

end Gauss

variable {α J : Type}

def gaussLat (g : α → Gauss p ι) (k : ℕ) : Mlat p ι :=
  ⨅ i, (g i).lat k

/-- Numbering homogeneous monomials by a column index set J; this extra flexibility
lets the column type be defeq to literal slots'. -/
structure Numbering (ι J : Type) where
  n : ι → ℕ
  idx : J ≃ ((i : ι) → Fin (n i + 1))

namespace Numbering
variable (N : Numbering ι J)

/-- Monomial exponent. -/
def pow (j : J) (i : ι) : ℕ := N.idx j i

def oriented (rev : ι → Bool) (j : J) (i : ι) : ℕ :=
  if rev i then N.n i - N.pow j i else N.pow j i

def Exact (a : ι → Marker.Ori) (k : ℕ) : Prop :=
  ∀ i, (N.n i : ℝ) = (k : ℝ) * (a i).aperture

variable [Fintype ι] {K : Type*} [CommRing K]

def coeff (j k : ℕ) (z : K) : K := k.choose j * z ^ (k-j)

/-- Change *from* shifted coordinates in this orientation to the global
basis. Column k is the coefficient vector of the monomial in num and den
with exponents `N.pow k` and `N.n - N.pow k`. -/
def expand (rev : ι → Bool) (c : ι → K) : Matrix J J K :=
  Matrix.of fun j k => ∏ i, coeff (N.oriented rev j i) (N.pow k i) (-c i)

/-- Change *to* shifted coordinates. -/
def read (rev : ι → Bool) (c : ι → K) : Matrix J J K :=
  Matrix.of fun j k => ∏ i, coeff (N.pow j i) (N.oriented rev k i) (c i)

end Numbering

variable [Fintype ι]

def Gauss.weight (g : Gauss p ι) (N : Numbering ι J) (j : J) : ℝ :=
  ∑ i, (N.pow j i : ℝ) * (g.disc i).r

variable [Fintype J] {K : Type} [NormedField K] [IsUltrametricDist K]

def Gauss.Feasible (g : Gauss p ι) (a : ι → Marker.Ori) (k : ℕ)
    (N : Numbering ι J) (c : ι → K) (x : J → K) : Prop :=
  ∀ j, ↑((k : ℝ) * g.price a - g.weight N j) ≤ valp p ((N.read g.rev c).mulVec x j)

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
