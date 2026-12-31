module

public import OAI.NumberTheory.Langlands.DistributionDefs
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeWave

/-!
# Wave at a compact Lie level

P1, especially wave:distribution. A `LieWave` contains the raw data `L`, `Ω`
and `X` (a decomposition of the diffusion form). Only values of `L` on smooth compactly
supported tests are significant; and only the form `A`, not the particular decomposition.

* `IsWaveForm` describes the Lévy-type structure itself.
* `IsLieWave` adds the spectral and marginal properties.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

/-- Wave data at a Lie level. -/
structure LieWave (G : Type*) [Group G] [TopologicalSpace G] [MeasurableSpace G] where
  L : (TimeGroup G → ℂ) → ℂ
  Ω : Measure (TimeGroup G)
  n : ℕ
  X : Fin n → LieAlg G

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

namespace LieWave

open LieTheory.Langlands

instance : Nonempty (LieWave G) := ⟨⟨0, 0, 0, 0⟩⟩

variable (W : LieWave G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive semidefinite form on the dual Lie algebra of `G`. -/
def A (l : LieAlg G →L[ℝ] ℝ) : ℝ :=
  ∑ i, (l (W.X i)) ^ 2

/-- Vanishing of diffusion. -/
def PureJump : Prop := ∀ i, W.X i = 0

/-- Pairing `A` with the Hessian (second derivative in the compact directions at `1`,
in exponential coordinates). -/
def diff (f : TimeGroup G → E) : E :=
  ∑ i, leftJet 2 (fun g => f (1, g)) 1 (fun _ => W.X i)

/-- Wave on a real test. -/
def Lreal (f : TimeGroup G → ℝ) : ℝ :=
  (W.L fun z => f z).re

end LieWave

/-- Lévy-type decomposition (`diff` uses only compact directions). -/
structure IsWaveForm (W : LieWave G) : Prop extends IsCentralDistribution W.L where
  real {f} : IsGroupTest f → W.L (fun z => conj (f z)) = conj (W.L f)
  inv {f} : IsGroupTest f → W.L (fun z => f z⁻¹) = W.L f
  finiteOffOne : FiniteOffOne W.Ω
  second : ∃ U ∈ 𝓝 (1 : TimeGroup G), IntegrableOn (fun z => ‖LieAlg.log z‖ ^ 2) U W.Ω
  central_Ω : IsCentralMeasure W.Ω
  inv_Ω : mapOrZero (·⁻¹) W.Ω = W.Ω
  decomp {f} : IsGroupTest f → (∀ z, f z⁻¹ = f z) → f 1 = 0 →
    Integrable f W.Ω ∧ W.L f = (∫ z, f z ∂W.Ω) + W.diff f

theorem IsWaveForm.map_inv_eq {W : LieWave G} (hw : IsWaveForm W) :
    W.Ω.map (·⁻¹) = W.Ω :=
  (mapOrZero_eq_self_iff.mp hw.inv_Ω).2

/-- Wave associated to the prime law, with character formula and marginal. -/
structure IsLieWave (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (W : LieWave G) : Prop extends IsWaveForm W where
  spectrum : IsSpectrum S h
  char (ρ : UDual G) {f : ℝ → ℂ} : ContDiff ℝ ∞ f → HasCompactSupport f →
    W.L (fun z => f z.1.toAdd * ρ.char z.2) = modeWave S h ρ f
  marginal : (W.Ω.map (fun z => z.1.toAdd)).restrict (Set.Ioi 0) = betaMeasure Set.univ
  prime (q : Nat.Primes × ℕ+) : q.1 ∉ S →
    W.Ω.restrict {z | z.1.toAdd = primeTime q} =
      ENNReal.ofReal (primeWeight q) • mapOrZero
        (fun g => (Multiplicative.ofAdd (primeTime q), g ^ q.2.val)) (h q.1)

theorem IsLieWave.prime_of_borel [ContinuousMul G] [BorelSpace G]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {W : LieWave G}
    (hw : IsLieWave S h W) (q : Nat.Primes × ℕ+) (hq : q.1 ∉ S) :
    W.Ω.restrict {z | z.1.toAdd = primeTime q} =
      ENNReal.ofReal (primeWeight q) • (h q.1).map
        (fun g ↦ (Multiplicative.ofAdd (primeTime q), g ^ q.2.val)) := by
  rw [hw.prime q hq, mapOrZero_eq_map (by fun_prop)]

/-- Choose the wave if it exists. -/
def lieWave (S : Set Nat.Primes) (h : Nat.Primes → Measure G) : LieWave G :=
  Classical.epsilon (IsLieWave S h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
