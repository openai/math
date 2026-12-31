module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Mirror

/-!
# Uniform purchase conditions and cell colors

At a prime `p` we may restrict to any sector A of frozen samples.
`Saturated` is the uniform price-gap criterion for infinite profile
on a noncentral cell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal

variable {L M : Type} [Finite L] [Finite M]
variable {p : Nat.Primes}

abbrev TrialAt (V : Venue) (p : Nat.Primes) (L : Type) [Finite L] :=
  ∀ i : V.cross.sample p, State (V.cross.loc p i).D.data L

/-- The fixed (sector-dependent) purchase is uniformly free.
We work with constant tests on a cell. -/
def Buys (s : Raster V L) (A : Set (V.B.sample p)) (t : TrialAt V p L) :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ σ in through, ∀ i : V.cross.sample p,
    i.2.1 ∈ A → (s σ p i).gap (t i) ≤ ε

variable {X : Type} [Finite X]

/-- Constant depth on a cell. -/
def ink (c : Cell Plane) (d : ℝ) :=
  (c : Set Plane).indicator (fun _ => d)

def swatch (a : Apt V.N) (x : L → X) (r : Reading p X)
    (c : Cell Plane) (d : ℝ) : TrialAt V p L :=
  fun i => ((V.cross.loc p i).test a 0 r (ink c d)).pull x

/-- Positive datum of a signal held at center: infinite profile on the cell. -/
def Saturated (s : Raster V L) (A : Set (V.B.sample p))
    (a : Apt V.N) (x : L → X) (r : Reading p X) (c : Cell Plane) :=
  ∀ d, Buys s A (swatch a x r c d)


/-- Retains all colors of a symbol. -/
def Retains (s : Raster V L) (t : Raster V M) (f : M → L) (y : Code L) : Prop :=
  ∀ ⦃p : Nat.Primes⦄ ⦃A : Set (V.B.sample p)⦄ ⦃a : Apt V.N⦄
    ⦃X : Type⦄ [Finite X] ⦃x : L → X⦄ ⦃r : Reading p X⦄ ⦃c : Cell Plane⦄,
    info x ≤ y → r.Valid → (¬c.IsCentral) → c.CompactVert →
    Saturated s A a x r c →
    Saturated t A a (x ∘ f) r c

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
