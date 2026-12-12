module

public import Mathlib

@[expose] public noncomputable section

open scoped Manifold Topology ContDiff
open MeasureTheory

namespace OAI.Yamabe

abbrev Coord4 := EuclideanSpace ℝ (Fin 4)

abbrev Sphere4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1)

/-- Exoticity is unoriented. The homeomorphism also implies compactness,
Hausdorff separation and second countability. -/
def ExoticFourSphere (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X] : Prop :=
  IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ Sphere4) ∧ ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ Sphere4)

section

variable (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X]

/-- Mathlib smooth Riemannian metric on a four-manifold. -/
abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ Coord4 (TangentSpace (𝓡 4) (M := X))

variable {X}

namespace SmoothMetric

/-- Standard coordinate vector. -/
def e (i : Fin 4) : Coord4 := EuclideanSpace.single i 1

/-- A four-by-four real matrix. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- Metric components in a chart. Evaluate at `y` in its target. -/
def coeff (g : SmoothMetric X) (x : X) (y : Coord4) : Mat :=
  let ψ := (chartAt Coord4 x).symm
  let dψ := mfderiv (𝓡 4) (𝓡 4) ψ y
  Matrix.of fun i j ↦ g.inner (ψ y) (dψ (e i)) (dψ (e j))

/-- Coordinate derivative ∂ᵢ f. -/
def partialCoord (i : Fin 4) (f : Coord4 → ℝ) (y : Coord4) : ℝ :=
  fderiv ℝ f y (e i)

/-- Christoffel symbol Γᵏᵢⱼ of metric with coefficients h. -/
def christoffel (h : Coord4 → Mat) (k i j : Fin 4) (y : Coord4) : ℝ :=
  ∑ l, (h y)⁻¹ k l *
    (partialCoord i (fun z ↦ h z l j) y +
     partialCoord j (fun z ↦ h z i l) y -
     partialCoord l (fun z ↦ h z i j) y) / 2

/-- Ricci component trace(w ↦ R(w, ∂ᵢ)∂ⱼ) in coordinates. -/
def ricci (h : Coord4 → Mat) (i j : Fin 4) (y : Coord4) : ℝ :=
  let Γ := christoffel h
  ∑ k, (partialCoord k (Γ k i j) y - partialCoord i (Γ k k j) y +
         ∑ l, (Γ k k l y * Γ l i j y - Γ k i l y * Γ l k j y))

/-- Scalar curvature (round sphere positive). -/
def scalarCurvature (g : SmoothMetric X) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let h := g.coeff x
  ∑ i, ∑ j, (h y)⁻¹ i j * ricci h i j y

/-- |du|². -/
def gradSq (g : SmoothMetric X) (u : X → ℝ) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let f := u ∘ (chartAt Coord4 x).symm
  ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * partialCoord i f y * partialCoord j f y

variable [MeasurableSpace X]

/-- A measure is the volume measure if its coordinate expression in each
chart is sqrt(det g) times Lebesgue measure. -/
def IsVolume (g : SmoothMetric X) (μ : Measure X) : Prop :=
  ∀ (x : X) (s : Set Coord4), MeasurableSet s → s ⊆ (chartAt Coord4 x).target →
    μ ((chartAt Coord4 x).symm '' s) =
      ∫⁻ y in s, ENNReal.ofReal (Real.sqrt (g.coeff x y).det)

/-- Volume measure (when volume exists and is unique). -/
def vol (g : SmoothMetric X) : Measure X :=
  Classical.epsilon g.IsVolume

/-- ‖R⁻‖₂. -/
def negNorm (g : SmoothMetric X) : ℝ :=
  Real.sqrt (∫ x, (max (-g.scalarCurvature x) 0) ^ 2 ∂g.vol)

/-- Four-dimensional Yamabe quotient, to be evaluated on smooth positive u. -/
def yamabeQuotient (g : SmoothMetric X) (u : X → ℝ) : ℝ :=
  (∫ x, 6 * g.gradSq u x + g.scalarCurvature x * (u x) ^ 2 ∂g.vol) /
    Real.sqrt (∫ x, (u x) ^ 4 ∂g.vol)

/-- Infimum of Yamabe quotient on smooth positive functions. -/
def yamabeConstant (g : SmoothMetric X) : EReal :=
  ⨅ (u : X → ℝ) (_ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (_ : ∀ x, 0 < u x), (g.yamabeQuotient u : EReal)

end SmoothMetric

variable (X) [MeasurableSpace X]

/-- The supremum of the Yamabe constants over all smooth metrics. -/
def yamabeInvariant : EReal :=
  ⨆ g : SmoothMetric X, g.yamabeConstant

/-- Uniform curvature and Yamabe bounds, including uniqueness of the volume measure. -/
def YamabeBounds (c : ℝ) : Prop :=
  (∀ g : SmoothMetric X, (∃! μ, g.IsVolume μ) ∧ c ≤ g.negNorm) ∧
    ((-8 * Real.sqrt 2 * Real.pi : ℝ) : EReal) ≤ yamabeInvariant X ∧
    yamabeInvariant X ≤ ((-c : ℝ) : EReal)

end

/-- There are infinitely many pairwise nondiffeomorphic exotic four-spheres and a
common constant `c > 0` such that every smooth metric on each sphere satisfies
`‖R⁻‖₂ ≥ c` and each Yamabe invariant lies in `[-8√2π, -c]`. -/
theorem family :
  ∃ c : ℝ, 0 < c ∧
  ∃ (X : ℕ → Type)
    (_ : ∀ i, TopologicalSpace (X i))
    (_ : ∀ i, ChartedSpace Coord4 (X i))
    (_ : ∀ i, IsManifold (𝓡 4) ∞ (X i))
    (_ : ∀ i, MeasurableSpace (X i))
    (_ : ∀ i, BorelSpace (X i)),
    (∀ i, ExoticFourSphere (X i) ∧ YamabeBounds (X i) c) ∧
    ∀ i j, i ≠ j → ¬ Nonempty (X i ≃ₘ⟮𝓡 4, 𝓡 4⟯ X j) := by
  sorry

end OAI.Yamabe
