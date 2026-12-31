module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.PropagationSpec
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open scoped ENNReal InnerProductSpace Real Topology
namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral

/-- A test function with positive lower and upper bounds. -/
structure Test (X : Type) [MeasurableSpace X] where
  f : X → ℝ
  meas : Measurable f
  bounds : ∃ r R, 0 < r ∧ r ≤ R ∧ ∀ x, f x ∈ Icc r R

variable {X : Type} [MeasurableSpace X]

def Test.cost (b : Test X) (μ ν : Measure X) : ℝ :=
  ((∫ x, b.f x ∂μ) + ∫ x, (b.f x)⁻¹ ∂ν) / 2

/-- Hellinger affinity, using the variational definition.
For finite measures, equivalently the integral of the geometric mean
of densities with respect to a common sigma-finite dominating measure. -/
def affinity (μ ν : Measure X) : ℝ :=
  ⨅ b : Test X, b.cost μ ν


/-- $g$ is an $H^1$ square root of the density of $τ$, with $‖g'‖_2 ≤ |d|$.
We use a locally absolutely continuous representative. For the law restricted
to positive lifetimes, this gives $H^1$ of the **zero extension**. -/
structure Root (τ : Measure ℝ) (d : ℝ) (g : ℝ → ℝ) : Prop where
  density : τ = volume.withDensity (fun x => ENNReal.ofReal (g x ^ 2))
  nonneg (x) : 0 ≤ g x
  memLp : MemLp g 2
  ac (a b) : AbsolutelyContinuousOnInterval g a b
  memLp_deriv : MemLp (deriv g) 2
  bound : ∫ x, deriv g x ^ 2 ≤ d ^ 2

/-- Law on finite lifetimes (viewed as a measure on all reals). -/
def finitePart (τ : Measure ℝ≥0∞) : Measure ℝ :=
  (τ.restrict (Iio ⊤)).map ENNReal.toReal

def sine (a L x : ℝ) : ℝ :=
  √(2 / L) * Real.sin (π / L * (x - a))

/-- Sine-squared law on the interval. -/
def profile (a L : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo a (a + L))).withDensity
    (fun x => ENNReal.ofReal (sine a L x ^ 2))

def sd (ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.evariance id ν ^ (1 / 2 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (S : System E)


/-- `Tr(ρ U(t))` in the ensemble representation. -/
def overlap (h : ℝ) (ψ : State E) (t : ℝ) : ℂ :=
  ∑' n, ⟪ψ.vec n, (S.evolve h t ψ).vec n⟫_ℂ

/-- Energy distribution by characteristic function. Since
$U(t) = \exp(-itH/h)$, this is the spectral measure for $H$
in state $ψ$. -/
def IsLaw (h : ℝ) (ψ : State E) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ s : ℝ, charFun ν s = overlap S h ψ (-h * s)

/-- The unique energy law (for positive h). -/
def law (h : ℝ) (ψ : State E) : ProbabilityMeasure ℝ :=
  Classical.epsilon (IsLaw S h ψ)

/-- Energy standard deviation, scaled by h. Infinite for infinite second moment. -/
def scaled (h : ℝ) (ψ : State E) : ℝ≥0∞ :=
  sd (law S h ψ) / ENNReal.ofReal h

def life (μ : ProbabilityMeasure (E × E)) : Measure ℝ≥0∞ :=
  μ.toMeasure.map (S.vf.life .future)

def explosive (μ : ProbabilityMeasure (E × E)) : Prop :=
  ∀ᵐ z ∂μ.toMeasure, z ∈ S.explosion .future

def safe (μ : ProbabilityMeasure (E × E)) : Prop :=
  ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega ∧
    (S.vf.life .future z = ⊤ ∨ z ∈ S.explosion .future)

/-- Pure semiclassical family in the graph domain for positive h. -/
def PureDomain (ψ : ℝ → State E) : Prop :=
  ∀ h : ℝ, ∃ v : Wave E, ∃ hv : ‖v‖ = 1, ψ h = Ensemble.pure v hv ∧
    (0 < h → ∃ w, Hamilton.graph S.pot h v w)


def D {ι : Type} (l : Filter ι) (h : ι → ℝ) (ψ : ι → State E) : ℝ≥0∞ :=
  liminf (fun i => scaled S (h i) (ψ i)) l

/-- Conclusions forcible from the initial semiclassical law. -/
structure Limit {ι : Type} (l : Filter ι) (h : ι → ℝ) (ψ : ι → State E)
    (μ : ProbabilityMeasure (E × E)) : Prop where
  hellinger (hs : safe S μ) (t : ℝ) (ht : 0 < t) :
    limsup (fun i => ‖overlap S (h i) (ψ i) t‖) l ≤
      affinity (life S μ) ((life S μ).map (· - ENNReal.ofReal t))
  window (he : explosive S μ) {T : ℝ≥0∞}
      (hT : ∀ᵐ z ∂μ.toMeasure, S.vf.life .future z = T)
      (center : ι → ℝ) (C : ℝ) :
    Tendsto (fun i =>
      (law S (h i) (ψ i)).toMeasure.real (Metric.closedBall (center i) (C * h i))) l (𝓝 0)
  regular (hs : safe S μ) (hD : D S l h ψ ≠ ⊤) :
    ∃ g, Root (finitePart (life S μ)) (D S l h ψ).toReal g
  width (he : explosive S μ) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
      (hint : ∀ᵐ z ∂μ.toMeasure, (S.vf.life .future z).toReal ∈ Icc a (a + L)) :
    ENNReal.ofReal (π / L) ≤ D S l h ψ ∧
    (D S l h ψ = ENNReal.ofReal (π / L) → finitePart (life S μ) = profile a L)


structure Theory : Prop where
  law_spec {h : ℝ} (hh : 0 < h) (ψ : State E) (ν : ProbabilityMeasure ℝ) :
    IsLaw S h ψ ν ↔ ν = law S h ψ
  trace (h : ℝ) (ψ : State E) (t : ℝ) {ι : Type} (e : HilbertBasis ι ℂ (Wave E)) :
    HasSum (fun i => ⟪e i, ψ.density (Hamilton.evolution S.pot h t (e i))⟫_ℂ)
      (overlap S h ψ t)
  pure_moment {ψ : ℝ → State E} (hψ : PureDomain S ψ) {h : ℝ} (hh : 0 < h) :
    MemLp id 2 (law S h (ψ h)).toMeasure
  safe_of {μ : ProbabilityMeasure (E × E)}
      (hok : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega ∧ z ∉ S.collision .future) : safe S μ
  limits {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {h : ι → ℝ}
      {ψ : ι → State E} {μ : ProbabilityMeasure (E × E)}
      (hi : Initial l h ψ μ) : Limit S l h ψ μ
  attain {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (z : E × E)
      (he : z ∈ S.explosion .future)
      (ht : (S.vf.life .future z).toReal = a + L) :
    ∃ (ψ : ℝ → State E) (μ : ProbabilityMeasure (E × E)),
      PureDomain S ψ ∧ Initial (𝓝[>] 0) id ψ μ ∧
      explosive S μ ∧
      (∀ᵐ y ∂μ.toMeasure, (S.vf.life .future y).toReal ∈ Icc a (a + L)) ∧
      μ.toMeasure = (profile 0 L).map (fun t => S.vf.flow t z) ∧
      Tendsto (fun h => scaled S h (ψ h)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (π / L))) ∧
      Tendsto (fun h => ∫ x, x ∂law S h (ψ h)) (𝓝[>] 0) (𝓝 (‖z.2‖ ^ 2 / 2 - S.pot z.1))

end OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral
