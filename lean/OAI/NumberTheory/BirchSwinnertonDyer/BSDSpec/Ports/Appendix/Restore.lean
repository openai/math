module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Expansions


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal

namespace BSDSpec.Ports.Appendix
open Disk
namespace Restore

/-- Absolute mean o(H⁻ᵠ) on the disks |z-H| ≤ θH. -/
def Decay (W : ℂ → ℝ) (θ q : ℝ) : Prop :=
  (fun H : ℝ => ∫ z in closedBall (H : ℂ) (θ * H), |W z|) =o[atTop]
    fun H => H ^ (2 - q)

/-- Disk comparisons off E. -/
def Tests (μ : Mass) (E : Set ℂ) : Prop :=
  ∀ z r, 0 < r → closedBall z r ⊆ Eᶜ → μ.val (closedBall z r) = 0

def Supported (μ : Mass) (E : Set ℂ) : Prop :=
  μ.pos.restrict Eᶜ = μ.neg.restrict Eᶜ

def logKernel (z w : ℂ) : ℝ :=
  Real.log ‖z - w‖

/-- Logarithmic representation. -/
def Represents (μ : Mass) (K : Set ℂ) (W : ℂ → ℝ) : Prop :=
  ∀ᵐ z ∂volume,
    μ.pos {z} = 0 ∧ μ.neg {z} = 0 ∧
    IntegrableOn (logKernel z) K μ.pos ∧ IntegrableOn (logKernel z) K μ.neg ∧
    W z = (∫ a in K, logKernel z a ∂μ.pos) - ∫ a in K, logKernel z a ∂μ.neg

def moment (μ : Mass) (K : Set ℂ) (j : ℕ) : ℂ :=
  (∫ a in K, a ^ j ∂μ.pos) - ∫ a in K, a ^ j ∂μ.neg

/-- At q=1: affine independence in the plane. -/
def Independent (E : Set ℂ) (q : ℝ) : Prop :=
  LinearIndependent ℝ (fun z : E => fun j : Fin (⌊q⌋₊ + 1) => (z : ℂ) ^ (j : ℕ))

def heat (z w : ℂ) : ℝ≥0∞ :=
  if z = w then ∞ else ENNReal.ofReal (-(logKernel z w))

/-- No nonzero finite positive measure carried by a compact subset has
finite logarithmic energy (equivalently test with probabilities). -/
def Polar (E : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ E →
    ∀ ν : Measure ℂ, IsFiniteMeasure ν → ν ≠ 0 → ν Kᶜ = 0 →
      ∫⁻ z, ∫⁻ w, heat z w ∂ν ∂ν = ∞

structure CompactComparison (W : ℂ → ℝ) (μ : Mass) (K : Set ℂ) : Prop where
  supported : Supported μ K
  total : μ.val K = 0
  represents : Represents μ K W
  moments (θ q : ℝ) : θ ∈ Ioo (0 : ℝ) 1 → 0 ≤ q →
    (Decay W θ q ↔ ∀ j ≤ ⌊q⌋₊, moment μ K j = 0)
  unique (θ q : ℝ) : θ ∈ Ioo (0 : ℝ) 1 → 0 ≤ q →
    Decay W θ q → Independent K q → W =ᵐ[volume] 0

variable {ι : Type} [Fintype ι] (c : ι → ℝ) (f : ι → ℂ → ℝ)

def combination : ℂ → ℝ :=
  ∑ i, c i • f i

structure Combines (m : ι → Mass) : Prop where
  mass : ∃ μ : Mass, Curvature (combination c f) μ ∧
    ∀ K, IsCompact K → μ.val K = ∑ i, c i * (m i).val K
  normalized : (∀ i, Normalized (f i)) → Normalized (combination c f)
  decay (θ q) : (∀ i, Decay (f i) θ q) → Decay (combination c f) θ q
  near (z) (a : ι → ℝ) :
    (∀ i, Near z (f i) (a i)) → Near z (combination c f) (∑ i, c i * a i)

end Restore

open Restore

structure Restore : Prop where
  /-- Comparison with compact exceptions. -/
  comparison (W μ K) : Curvature W μ → Normalized W →
    IsCompact K → Tests μ K → CompactComparison W μ K

  /-- From disk comparisons to values. -/
  removal (W μ E E' θ q) : Curvature W μ → Normalized W →
    θ ∈ Ioo (0 : ℝ) 1 → 0 ≤ q → Decay W θ q →
    IsClosed E → Polar E → Tests μ E →
    Independent E' q → (∀ z ∈ E \ E', ∃ a, Near z W a) →
      W =ᵐ[volume] 0 ∧ (∀ z a, Near z W a → a = 0)

  combine {ι : Type} [Fintype ι] (c : ι → ℝ) (f : ι → ℂ → ℝ) (m : ι → Mass) :
    (∀ i, Curvature (f i) (m i)) → Combines c f m

  estimates {P : Laurent.Plaza} {L : Laurent.Alphabet P} {B : Board L ℂ} {C : Canvas B}
    (F : Exact.Family C) (μ) : Exact.Stable F → Curvature F.rows.Φ μ →
    Normalized F.rows.Φ ∧ Decay F.rows.Φ (1/2) 1

  sharp (E) : ¬Polar E → ∀ m : ℕ, ∃ K W μ, IsCompact K ∧ K ⊆ E ∧
    Curvature W μ ∧ Tests μ K ∧ (∃ S, IsCompact S ∧ μ.val S ≠ 0) ∧
    Continuous W ∧ Normalized W ∧ (∀ j ≤ m, moment μ K j = 0) ∧
    W =O[Bornology.cobounded ℂ] fun z => (‖z‖ ^ (m+1))⁻¹

  polar (p U) : IsOpen U → CopolarOn p U → Polar {z ∈ U | ¬p z}

end BSDSpec.Ports.Appendix

end OAI.NumberTheory.BirchSwinnertonDyer
