module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Shape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Pays

/-!
# Interfaces in the proof via triangle cuts

The first two parts of the proof are lower and upper rate estimates.
The final part takes maxima of oscillatory shapes.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Absolute Haar product measure in x and y. -/
abbrev joint (G : Type*) [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] :=
  (kappa G).prod (kappa G)

/-- Wave profile to build an initial triangle. -/
structure Input (A : ℝ) (f : TimeGroup G → ℝ) : Prop where
  smooth : Smooth f
  bounds (z) : f z ∈ Icc 0 1
  supp : support f ⊆ {z | z.1.toAdd ∈ Icc (-1) 1}
  deriv (z) : ‖leftD f z‖ ≤ A

/-- Initial shape formed in relative coordinates. -/
def initial (φ ψ : TimeGroup G → ℝ) : Shape(G) :=
  fun z => scale z.1 * max (φ z.1 + ψ (z.2 * z.1⁻¹) - 1) 0

namespace Room

variable {E : Profile G → ℝ≥0∞} {w : ℝ}
variable (S : Room E w) (F : Frame G) (c : Profile G)

/-- Lower bound for the effective price: the Dirichlet bill in each axis
minus a constant error. Effective price adds back n times the expected
triangle volume, whereas the actual price subtracts n times actual codimension. -/
structure Lower (C : ℝ) : Prop where
  broad : c.mass < w
  cost (h : Shape(G)) (hh : ShapeBound c h) (i : Axis) (s : ℝ) (hs : 0 < s) :
    ∀ᶠ n in atTop, ∀ X, S.Covers c h X →
      Costs (joint G) (-S.price n X - C)
        (fun z => -(F.billStep i h s z - n * volumeDensity h z))

/-- Cheap realization: the y-direction bill plus error suffices for
the effective price.

We allow the density in the bill to be approximated, jointly with the
steps taken in lower bounds, thus also allowing a convenient passage
to right derivatives at the end of all comparisons. -/
structure Cheap (h : Shape(G)) (err : ℝ) : Prop extends F.Valid c h where
  bound : ∃ u, Approx (joint G) u (F.bill .y h) ∧
    ∀ s : ℝ, 0 < s → ∀ᶠ n in atTop,
      ∃ X, S.Covers c h X ∧ Costs (joint G) (S.price n X - err)
        (fun z => u s z - n * volumeDensity h z)

/-- Initial shapes are cheap. The error grows at most quadratically
in first derivative bounds A, plus lower order in second derivative-bound
parameter k*A (both parameters are for order-one derivatives). -/
def Upper : Prop :=
  ∃ M : ℝ, ∀ k : ℝ, 1 ≤ k → ∀ᶠ A in atTop,
    ∀ φ ψ, Input A φ → Input (k*A) ψ →
      S.Cheap F c (initial φ ψ) (M*A^2)

end Room

variable (F : Frame G) (E : Profile G → ℝ≥0∞)

/-- Lower estimate at sufficiently large widths. -/
def HasLower : Prop :=
  ∀ (c : Profile G), Continuous c →
    ∀ᶠ w in atTop, ∀ S : Room E w, ∃ C, S.Lower F c C

/-- Upper estimate for a fixed ceiling at all sufficiently large widths. -/
def HasUpper : Prop :=
  ∃ c : Profile G, Continuous c ∧
    ∀ᶠ w in atTop, ∀ S : Room E w, S.Upper F c

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
