module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff
public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace

/-!
# Overlap integral

Right-hand side of Paper 1 `price:overlap`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open TimeGroup

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)
local notation "G" => Gal(K/ℚ)

/-- Orbit relation on the time group. -/
def Orbit (z z' : TimeGroup G) : Prop :=
  ∃ j : ℤ, z'.1.toAdd = z.1.toAdd + j * logPrime v.p ∧ Matched v j z.2 z'.2

open Classical in
/-- Contact, zero off-orbit and on the diagonal. -/
def contact (z z' : TimeGroup G) : ℝ :=
  if h : ∃ j : ℤ, z'.1.toAdd = z.1.toAdd + j * logPrime v.p then
    Real.exp z.1.toAdd * coeff v h.choose z.2 z'.2
  else 0

/-- Overlap integral in the aperture formula. -/
def overlap (a b : Profile G) : ℝ :=
  ∫ z, a z * (∑' z', b z' * contact v z z') ∂kappa G

/-- D bounds in each orbit the sum of pair-depths for the increments a,b.
Immediate from bounds for ages, cross contacts and leg counts.
For single legs in an orbit this is sharp in the sense needed in
`price:ordinary`: (age₁ + age₂) × contact. -/
def DepthBound (a b : Profile G) (D : ℝ) : Prop :=
  ∀ (z : TimeGroup G) (s t : Finset (TimeGroup G)),
    (∀ x ∈ s, Orbit v z x ∧ a x ≠ 0) →
    (∀ y ∈ t, Orbit v z y ∧ b y ≠ 0) →
    ∑ x ∈ s, ∑ y ∈ t, (a x + b y) * contact v x y ≤ D

/-- At most one leg per orbit. -/
def ThinOrbits (a : Profile G) : Prop :=
  ∀ x y, Orbit v x y → a x ≠ 0 → a y ≠ 0 → x = y

/-- Each leg in a matched by some leg in b of sufficiently larger age.
For positive D, implies distinct points in the same orbit (by contact). -/
def MatchedThrough (a b : Profile G) (D : ℝ) : Prop :=
  ∀ x, a x ≠ 0 → ∃ y, D ≤ (b y - a x) * contact v x y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
