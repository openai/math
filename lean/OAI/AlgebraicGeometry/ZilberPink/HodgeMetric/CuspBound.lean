module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UniformSeeds
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SmoothSample

/-!
# The moving-cusp estimate: interface

For *Effective Zilber–Pink*. This file specifies our uniform estimates
for a path from the face toward the cusp, with deformation.
The estimates are `CuspEstimate`, and a strengthening `Precise`
for a single PeriodVariation.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

open FlagGeneration.GrowthBounds

variable {n : Type} [DecidableEq n] [Fintype n]

/-- GL bidirectional cost. -/
def both {R : Type} [NormedRing R] (D : GL n R) : ℝ :=
  max ‖D.val‖ ‖(D⁻¹).val‖

/-- Deterministic trajectory along a straight arc on the face. -/
def leg (B : BoundaryPair E ι) (y : B.D.Mark) (a : ι → ℂ) (s : ℂ) : B.D.Mark :=
  Classical.epsilon fun z => ∃ p : Path y z,
    ∀ i, center B (p i) = center B y + ((i : ℝ) * s : ℂ) • a

def faceVal (B : BoundaryPair E ι) (y : B.D.Mark) : B.A →+* ℂ :=
  (B.base.pt (B.D.loc y)).toRingHom

/-- Distinguished log-argument over the radius. -/
def logRay (t : ℝ) : ℂ :=
  (t / (2 * Real.pi)) * Complex.I

open GeneralLinearGroup

/-- Reference metric gauge: Hodge orthonormal real frame. -/
def gauge (b : NearbyMark B) (V : PeriodVariation B n) (y : B.D.Mark) (t : ℝ) : GL n ℝ :=
  let F := V.F (b.seat y (logRay t))
  let H := V.vine.pair.H F
  Classical.epsilon fun D : GL n ℝ =>
    let S := D.val.map Complex.ofReal
    Sᴴ * H * S = 1

variable [Tangent.Current]
variable {b : NearbyMark B} {V : PeriodVariation B n}

def SmoothGaugeBound (K : ℕ) (D : GL n ℝ) (x : B.U.Mark) (V : PeriodVariation B n) : Prop :=
  ∀ e (S : GL n ℂ), OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame V.vine.pair (V.F x) e S.val →
    both ((map (algebraMap ℝ ℂ) D)⁻¹ * S) ≤ K

/-- Supply a transport smooth sample at a place and deformation.
The sample flag is evaluated at a controlled argument lift τ, the
arithmetic label incorporates additional turns k. -/
def Launch (c : BoundaryVariation b V) (y : B.D.Mark) (a : ι → ℂ) (s τ : ℂ) (x : B.U.Mark) : Prop :=
  ∀ (s₀ : B.D.Mark) (a₀ : ι → ℂ) (φ : ℂ →+* ℂ)
    (h : φ.comp (B.D.eval s₀) = B.D.eval y),
    φ ∘ a₀ = a → ∀ k : ℤ,
    V.vine.Hit (b.arc s₀ a₀) φ s (τ + (k : ℂ))
      ⟨V.F x, V.vine.pair, (map (algebraMap ℚ ℚ_[2]) (turn b V.toArithmeticSystem)) ^ (-k) *
        c.panel.tr s₀ y (Tangent.via φ h)⟩

/-- Sample accuracy for the nilpotent orbit of the (moving)
limiting mixed Hodge structure at point z on the arc. -/
def Accurate (c : BoundaryVariation b V) (z : B.D.Mark) (τ : ℂ) (x : B.U.Mark) (t : ℝ) : Prop :=
  ∃ g : GL n ℂ, ‖g.val - 1‖ ≤ Real.exp (-t/2) ∧
    V.F x = FlagInterpolation.push (g.val * NormedSpace.exp (τ • c.nc)) (c.fiber z).F

def Neighborhood (K : ℕ) (u : ℝ) (c : BoundaryVariation b V)
    (y : B.D.Mark) (a : ι → ℂ) (g : Matrix n n B.A) : Prop :=
  ∀ (s : ℂ), ‖s‖ < Real.exp (- (K * u)) →
    let z := leg B y a s
    center B z = center B y + s • a ∧ ContinuousAt (leg B y a) s ∧
    bulk B z ≤ Real.exp (K * u) ∧
    IsUnit (g.map (faceVal B z)) ∧
    max ‖g.map (faceVal B z)‖ ‖(g.map (faceVal B z))⁻¹‖ ≤ Real.exp (K * u) ∧
    both (c.P z) ≤ Real.exp (K * u) ∧
    ∀ (t : ℝ) (τ : ℂ), K * u ≤ t → ‖Puiseux.q τ‖ = Real.exp (-t) → |τ.re| ≤ 1 →
      let x := b.seat z τ
      Launch c y a s τ x ∧
      Accurate c z τ x t ∧
      SmoothGaugeBound K (gauge b V y t) x V

/-- Estimates on one PeriodVariation. No external conditions.

q = allowance for dR flag gauges (GrowthBounds HeightBound)
K = output bound
S = face region
u = depth encompassing base coordinates, slope, inverse norms
t = cusp depth, ≥Ku
-/
structure CuspEstimate (S : Set B.D.Mark) (c : BoundaryVariation b V) (q K : ℕ) : Prop where
  ge : 2 ≤ K
  light : HeightBound.withinBound .two K c.N
  polar : max ‖V.vine.pair.Q‖ ‖V.vine.pair.Q⁻¹‖ ≤ K
  gauge_bound (y : B.D.Mark) (hy : y ∈ S) (d t : ℝ)
    (hd : 1 ≤ d) (h : bulk B y ≤ Real.exp d) (ht : K * d ≤ t) :
    both (gauge b V y t) ≤ t ^ K
  neighborhood (g e) (hg : V.Adapts g e) (pg : HeightBound.withinBound .two q g)
    (y : B.D.Mark) (hy : y ∈ S) (a : ι → ℂ) (u : ℝ) (hu : 1 ≤ u)
    (h : bulk B y ≤ Real.exp u) (ha : ‖a‖ ≤ Real.exp u)
    (unit : IsUnit (g.map (faceVal B y)))
    (inv : ‖(g.map (faceVal B y))⁻¹‖ ≤ Real.exp u)
    (pol : ‖(V.J.map (faceVal B y))⁻¹‖ ≤ Real.exp u) :
    Neighborhood K u c y a g

/-- Sharper estimate for a single PeriodVariation:
the metric gauge is close (with polynomial cost in **base**
depth only) to the scaled weight gauge. Cost K also absorbs
a fixed choice of weight basis. -/
def Precise (S : Set B.D.Mark) (c : BoundaryVariation b V) (K : ℕ) : Prop :=
  2 ≤ K ∧ ∃ (h : n → ℤ) (R : GL n ℚ), HeightBound.withinBound .two K (h,R) ∧
    (∀ y j, (c.fiber y).W j =
      FlagInterpolation.push (map (algebraMap ℚ ℂ) R).val (FlagInterpolation.std (-h)) (-j)) ∧
    ∀ y ∈ S, ∀ (d t : ℝ), 1 ≤ d → bulk B y ≤ Real.exp d → K * d ≤ t →
      ∃ Δ : GL n ℝ,
        Δ.val = diagonal (fun i => t ^ (((V.w : ℝ) - h i)/2)) ∧
        both ((gauge b V y t)⁻¹ * (map (algebraMap ℚ ℝ) R * Δ)) ≤ (2*d) ^ K

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
