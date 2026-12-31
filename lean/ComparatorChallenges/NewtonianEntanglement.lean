module

public import Mathlib

/-!
# Entanglement in the Newtonian six-body problem with a Gaussian classical limit
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace OAI.MathematicalPhysics.NewtonianEntanglement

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

open Module InnerProductSpace

/-- Von Neumann entropy in nats, counting eigenvalues with their multiplicities. -/
def entropy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i : Σ z : ℂ, (exists_hilbertBasis ℂ (End.eigenspace ρ.toLinearMap z)).choose,
    ENNReal.ofReal (-(i.1.re * Real.log i.1.re))

open Classical in
/-- Trace out Y by integrating rank-one operators over the complementary positions. -/
def cutEntropy {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    (e : Z ≃ᵐ Y × X) (ψ : Wave Z) : ℝ≥0∞ :=
  let slice : Y → Wave X := fun y =>
    if h : MemLp (fun x => ψ (e.symm (y, x))) 2 volume then h.toLp _ else 0
  entropy (∫ y, rankOne ℂ (slice y) (slice y))

open Classical in
def entanglement (S : Set (Fin 6)) (ψ : Wave (Lab 6 3)) : ℝ≥0∞ :=
  let q := (MeasurableEquiv.toLp 2 (Fin 6 → EuclideanSpace ℝ (Fin 3))).symm
  cutEntropy ((q.trans (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ => EuclideanSpace ℝ (Fin 3)) (· ∈ S))).trans MeasurableEquiv.prodComm) ψ

/-- Six equal masses in three dimensions admit pure product launches with
zero initial entropy and a standard Gaussian limit in physical positions
and velocities. For the same evolution, every normalized pure family with
this limit has diverging entropy across every nontrivial bipartition as
h tends to zero, uniformly on compact time sets avoiding zero. -/
theorem sixBodyEntanglement :
    let m := fun _ : Fin 6 => (1 / 6 : ℝ)
    let g := Measure.pi fun _ : Fin 6 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))
    let scale := fun x : Fin 6 → EuclideanSpace ℝ (Fin 3) =>
      (WithLp.toLp 2 (fun i => √(m i) • x i) : Lab 6 3)
    let gaussianLimit := fun ψ : ℝ → Wave (Lab 6 3) =>
      ∃ (μ : ProbabilityMeasure (Lab 6 3 × Lab 6 3))
          (ρ : ℝ → ProbabilityMeasure (Lab 6 3 × Lab 6 3)),
        μ.toMeasure = (g.prod g).map (Prod.map scale scale) ∧
        (∀ h > 0, (ρ h).toMeasure = husimi h (fun i => if i = 0 then ψ h else 0)) ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 μ)
    ∃ U : ℝ → ℝ → Wave (Lab 6 3) ≃ₗᵢ[ℂ] Wave (Lab 6 3),
      (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      (∃ (u : ℝ → Fin 6 → Wave (EuclideanSpace ℝ (Fin 3))) (ψ : ℝ → Wave (Lab 6 3)),
        (∀ h i, ‖u h i‖ = 1) ∧
        (∀ h, ‖ψ h‖ = 1 ∧ ψ h =ᵐ[volume] fun x => ∏ i, u h i (x i)) ∧
        gaussianLimit ψ ∧ ∀ S h, entanglement S (ψ h) = 0) ∧
      ∀ ψ : ℝ → Wave (Lab 6 3), (∀ h, ‖ψ h‖ = 1) → gaussianLimit ψ →
        ∀ J : Set ℝ, IsCompact J → 0 ∉ J →
          ∀ M : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin 6),
            S.Nonempty → Sᶜ.Nonempty → ENNReal.ofReal M ≤ entanglement S (U h t (ψ h)) := by
  sorry

end OAI.MathematicalPhysics.NewtonianEntanglement
