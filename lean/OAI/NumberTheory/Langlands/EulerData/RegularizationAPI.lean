module

public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import Mathlib.Basic.Real.Sign

/-!
# Determinant and eta theorems of P3 §7

Interface like `SpectralAnalyticTheorem`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Complex
open scoped Real Topology

variable {K : Type} [Field K] [NumberField K]
  (D : EulerData K) {ι : Type} (m : ι → ℕ) (lam : ι → ℂ)

/-- Determinant property. The spectral zeta series in `u` converges on the indicated
half-plane and continues as `g u / (u-1)` for entire `g`; thus possibly a simple pole
at one, but regular at zero. -/
structure IsDeterminant (F : MerUnits) : Prop where
  entire : ∀ s, AnalyticAt ℂ F s
  regularized (s : ℂ) (hs : 1 < s.re) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ u : ℂ, 1 < u.re →
      HasSum (fun i ↦ (m i : ℂ) * (((s - lam i) / (2 * π)) ^ (-u))) (g u / (u - 1))) ∧
    F s = exp (-deriv (fun u ↦ g u / (u - 1)) 0)

/-- The positive real constant in the determinant formula. -/
def determinantConstant : ℂˣ :=
  (Units.mk0 (Real.sqrt 2 : ℂ) (by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (show (0:ℝ) < 2 by norm_num)))⁻¹ ^ D.shifts.card

/-- P3 (ana:determinant) with given degree-one spectrum. -/
def DeterminantLaw (b : ℝ → ℕ) : Prop :=
  ∃ F₀ F₁ F₂ : MerUnits,
    IsDeterminant b (fun t ↦ -I * t) F₀ ∧
    IsDeterminant m lam F₁ ∧
    IsDeterminant b (fun t ↦ 1 - I * t) F₂ ∧
    F₁ / (F₀ * F₂) = MerUnits.const D.determinantConstant * D.completedCentered /
      D.conductorFactor.translate (-(1/2))

/-- Prescribed residue of eta at zero. -/
def etaResidue : ℝ := (D.shifts.map Complex.im).sum / π

/-- P3 (ana:eta) with given degree-one ordinates, central multiplicity and
domain of continuation. Terms of ordinate zero are taken to be zero.
The local equation writes eta as its prescribed polar part plus an analytic
function, whose value at zero is the Laurent finite part. -/
def EtaLaw (ord : ι → ℝ) (m₀ : ℕ) (U : Set ℂ) : Prop :=
  ∃ eta g : ℂ → ℂ,
    (∀ u : ℂ, 1 < u.re →
      HasSum (fun i ↦ (m i : ℂ) * Real.sign (ord i) *
        (((|ord i| : ℝ) : ℂ) / (2 * π)) ^ (-u)) (eta u)) ∧
    MeromorphicOn eta U ∧
    AnalyticAt ℂ g 0 ∧
    (∀ᶠ u in 𝓝[≠] (0 : ℂ), eta u = D.etaResidue / u + g u) ∧
    ∀ ε, D.HasFE ε → (ε : ℂ) = (-1) ^ m₀ * exp (-I * π * g 0)

/-- Determinants and eta on critical spectrum. -/
structure DeterminantEtaLaw (m b : ℝ → ℕ) : Prop where
  determinant : D.DeterminantLaw m (fun t ↦ 1/2 + I * t) b
  eta : D.EtaLaw m id (m 0) Set.univ

/-- P3 (ana:determinant), (ana:eta) from the same hypotheses as
`SpectralAnalyticTheorem`. -/
def DeterminantEtaTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {m b : ℝ → ℕ},
    D.Tempered → D.HasSpectrum m b → D.DeterminantEtaLaw m b

end OAI.NumberTheory.Langlands.EulerData
