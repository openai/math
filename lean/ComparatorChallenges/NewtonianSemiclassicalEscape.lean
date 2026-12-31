module

public import Mathlib

/-!
# Semiclassical detection and the Newtonian escape threshold
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace OAI.MathematicalPhysics.NewtonianQuantum

open scoped ENNReal NNReal InnerProductSpace Real SchwartzMap LineDeriv

abbrev Lab (n d : ℕ) := PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
abbrev Wave (X : Type) [MeasureSpace X] := Lp (α := X) ℂ 2

variable {n d : ℕ}

/-- In mass-weighted coordinates xᵢ = √mᵢ qᵢ, the kinetic energy is Euclidean. -/
def positions (m : Fin n → ℝ) (x : Lab n d) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i => (√(m i))⁻¹ • x i

/-- The potential energy is -V, in units with G = 1. -/
def potential (m : Fin n → ℝ) (x : Lab n d) : ℝ :=
  (∑ i, ∑ j, m i * m j / ‖positions m x i - positions m x j‖) / 2

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev Grad (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  PiLp 2 (fun _ : Fin (Module.finrank ℝ E) => Wave E)

/-- The H¹ graph obtained by closing the gradient on compactly supported tests. -/
def HasGrad (x : Wave E) (dx : Grad E) : Prop :=
  (x, dx) ∈ closure ((fun f : 𝓢(E, ℂ) => (f.toLp 2 volume, WithLp.toLp 2
    (fun i => (∂_{(stdOrthonormalBasis ℝ E) i} f).toLp 2 volume))) ''
    {f | HasCompactSupport f})

/-- The graph of -h²Δ/2 - V, specified by its quadratic form. -/
def Hamiltonian (V : E → ℝ) (h : ℝ) (x y : Wave E) : Prop :=
  ∃ dx, HasGrad x dx ∧ ∀ z dz, HasGrad z dz →
    (h ^ 2 / 2 : ℝ) * ⟪dz, dx⟫_ℂ - (∫ a, V a * ⟪z a, x a⟫_ℂ) = ⟪z, y⟫_ℂ

/-- A strongly continuous unitary group solving Schrödinger's equation. -/
structure Schrodinger (V : E → ℝ) (h : ℝ) (U : ℝ → Wave E ≃ₗᵢ[ℂ] Wave E) : Prop where
  zero (x : Wave E) : U 0 x = x
  add (s t : ℝ) (x : Wave E) : U (s + t) x = U s (U t x)
  continuous (x : Wave E) : Continuous (fun t => U t x)
  comm {x y} : Hamiltonian V h x y → ∀ t, Hamiltonian V h (U t x) (U t y)
  equation {x y} : Hamiltonian V h x y →
    ∀ t, HasDerivAt (fun s => U s x) ((-Complex.I / h) • U t y) t

/-- Gaussian coherent state centered at position x and momentum p. -/
def packet (h : ℝ) (x p y : E) : ℂ :=
  Complex.exp (↑(⟪p, y - x⟫_ℝ / h) * Complex.I) *
    (((π * h) ^ (-(Module.finrank ℝ E : ℝ) / 4) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * h)) : ℝ) : ℂ)

/-- Husimi measure of a possibly mixed state represented by an ensemble.
The mixture weights are the squared norms of its components. -/
def husimi (h : ℝ) (ψ : ℕ → Wave E) : Measure (E × E) :=
  volume.withDensity fun z =>
    ENNReal.ofReal (((2 * π * h) ^ Module.finrank ℝ E)⁻¹ *
      ∑' i, ‖∫ y, ⟪packet h z.1 z.2 y, ψ i y⟫_ℂ‖ ^ 2)

end

def acceleration (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin d)) : Lab n d :=
  WithLp.toLp 2 fun i =>
    √(m i) • ∑ j, m j • ((‖q j - q i‖ ^ 3)⁻¹ • (q j - q i))

def SolvesAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (t s : ℝ) : Prop :=
  HasDerivWithinAt f v (Icc 0 t) s

/-- The classical trajectory survives until t and lands in B. -/
def reaches (m : Fin n → ℝ) (t : ℝ) (B : Set (Lab n d × Lab n d)) :
    Set (Lab n d × Lab n d) :=
  {z | ∃ f : ℝ → Lab n d × Lab n d, f 0 = z ∧ f t ∈ B ∧
    ∀ s ∈ Icc 0 t, let q := positions m (f s).1
      Function.Injective q ∧ SolvesAt f ((f s).2, acceleration m q) t s}

/-- At fixed radius the semiclassical limit counts classical survivors in the ball.
Taking the radius to infinity first gives one. For a launch law equivalent to
volume the two answers differ exactly from six bodies on. -/
theorem semiclassicalEscape (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3)
    (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ U : ℝ → ℝ → Wave (Lab n d) ≃ₗᵢ[ℂ] Wave (Lab n d),
      (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      ∀ (μ : ProbabilityMeasure (Lab n d × Lab n d)), μ.toMeasure ≪ volume →
      ∀ (ψ : ℝ → ℕ → Wave (Lab n d)), (∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) →
      ∀ μ₀ : ℝ → ProbabilityMeasure (Lab n d × Lab n d),
      (∀ h > 0, (μ₀ h).toMeasure = husimi h (ψ h)) →
      Tendsto μ₀ (𝓝[>] 0) (𝓝 μ) → ∀ t : ℝ, 0 < t →
        let detect := fun r h : ℝ =>
          (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal
        let classical := fun r => μ (reaches m t (Metric.ball 0 r))
        let survival := μ (reaches m t univ)
        (∀ r, Tendsto (detect r) (𝓝[>] 0) (𝓝 (classical r))) ∧
        Tendsto classical atTop (𝓝 survival) ∧
        (∀ h > 0, Tendsto (fun r => detect r h) atTop (𝓝 1)) ∧
        (volume ≪ μ.toMeasure → (survival ≠ 1 ↔ 6 ≤ n)) := by
  sorry

end OAI.MathematicalPhysics.NewtonianQuantum
