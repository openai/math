module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraPair
public import OAI.NumberTheory.Langlands.CompactURep
public import OAI.NumberTheory.Langlands.TimeGroup.Measure

/-!
# Spectra and spectral energy

P1, definitions entering `modes:energy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Classical Real ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Pole coefficient, 1 on the trivial representation and 0 otherwise. -/
def poleCoeff (ρ : UDual G) : ℝ :=
  if ∀ g, ρ.ρ g = 1 then 1 else 0

variable [MeasurableSpace G]

/-- Normalized character moment of a law. -/
def charMoment (μ : Measure G) (ρ : UDual G) : ℂ :=
  (∫ g, ρ.char g ∂μ) / ρ.dim

/-- Prime coefficient. -/
def traceCoeff (h : Nat.Primes → Measure G) (ρ : UDual G)
    (q : Nat.Primes × ℕ+) : ℂ :=
  charMoment (mapOrZero (fun g => g ^ q.2.val) (h q.1)) ρ

theorem traceCoeff_eq_charMoment [ContinuousMul G] [BorelSpace G] (h : Nat.Primes → Measure G) (ρ : UDual G)
    (q : Nat.Primes × ℕ+) :
    traceCoeff h ρ q = charMoment ((h q.1).map (fun g ↦ g ^ q.2.val)) ρ := by
  rw [traceCoeff, mapOrZero_eq_map (by fun_prop)]

/-- Spectral measure `𝓜_ρ`. -/
def modeMeasure (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ρ : UDual G) : Measure ℝ :=
  spectralMeasure S (poleCoeff ρ) (traceCoeff h ρ)

/-- Spectral residual `r_ρ`. -/
def modeResidual (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ρ : UDual G) : ℝ → ℝ :=
  spectralResidual S (poleCoeff ρ) (traceCoeff h ρ)

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Fourier sample matrix `F_ρ(t)`, integral entrywise (used only on integrable signals). -/
def sample (F : TimeGroup G → ℂ) (ρ : UDual G) (t : ℝ) :
    Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
  Matrix.of fun i j =>
    ∫ z, F z * ρ.ρ z.2⁻¹ i j * Complex.exp (Complex.I * t * z.1.toAdd) ∂TimeGroup.kappa G

/-- Squared Hilbert–Schmidt norm. -/
def hsSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Spectral energy with measures `M`. -/
def spectralEnergy (M : UDual G → Measure ℝ) (F : TimeGroup G → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (4 * π)) *
    ∑' ρ : UDual G, (ρ.dim : ℝ≥0∞) *
      ∫⁻ t, ENNReal.ofReal (hsSq (sample F ρ t)) ∂M ρ

end OAI.NumberTheory.Langlands.ArithmeticIntersections
