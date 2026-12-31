module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.Analysis.Langlands.ConvDef

/-!
# The energy law

API for the output of Part 2 used in subsequent spectral calculations.
See `stabilization:main`. Energies are evaluated on nonnegative real signals on the time
group; the values of `E` off that cone are irrelevant. Use ENNReal for nonnegative
possibly-infinite energy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Set Function Filter _root_.MeasureTheory TimeGroup
open scoped NNReal ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- A continuous interpolation property for finite-dimensional spaces of functions.
The additional condition can e.g. impose smoothness. -/
def Interpolates (E : (TimeGroup G → ℝ) → ℝ≥0∞)
    (Extra : (TimeGroup G → ℝ) → Prop) : Prop :=
  ∀ (V : Submodule ℝ C(TimeGroup G, ℝ)), FiniteDimensional ℝ V →
    (∀ (p : V) (z : TimeGroup G), ∃ q : V, ∀ x, q.val x = p.val (x * z)) →
    ∀ (S : Set V), IsCompact S →
    ∀ (K U : Set (TimeGroup G)), IsCompact K → K.Nonempty → IsOpen U → K ⊆ U →
    (∀ p ∈ S, ∀ x ∈ K, 0 < p.val x) →
    ∃ (T : V →ₗ[ℝ] C(TimeGroup G, ℝ)) (L : Set (TimeGroup G)) (M : ℝ≥0),
      IsCompact L ∧ L ⊆ U ∧
      (∀ p, support (T p) ⊆ L ∧ Extra (T p)) ∧
      (∀ᶠ x in nhdsSet K, ∀ p, T p x = p.val x) ∧
      (∀ p ∈ S, (0 ≤ (T p : TimeGroup G → ℝ)) ∧ E (T p) ≤ M)

def HasCutoffs (E : (TimeGroup G → ℝ) → ℝ≥0∞)
    (Extra : (TimeGroup G → ℝ) → Prop) : Prop :=
  ∀ (K U : Set (TimeGroup G)), IsCompact K → IsOpen U → K ⊆ U →
    ∃ f : TimeGroup G → ℝ, Continuous f ∧ Extra f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U ∧ (∀ᶠ x in nhdsSet K, f x = 1) ∧ 0 ≤ f ∧ f ≤ 1 ∧ E f ≠ ∞

/-- Right hand side in the affine height formula, of interest only at `f.mass < w`. -/
def energyHeight (E : (TimeGroup G → ℝ) → ℝ≥0∞) (w : ℝ) (f : Profile G) : ℝ≥0∞ :=
  ENNReal.ofReal ((w - f.mass) * f.moment) + E f.signal

/-- Affine height formula. -/
def HasAffineHeight (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop :=
  ∀ (f : Profile G) (w), f.mass < w → h w f = energyHeight E w f

/-- Arbitrarily small finite-energy bumps. -/
def HasTinyBumps (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop :=
  ∀ U ∈ nhds (1 : TimeGroup G), ∃ f : Profile G, tsupport f ⊆ U ∧ 0 < f.mass ∧ E f ≠ ∞

/-- Energy laws not including richness of domain. -/
structure Semienergy (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop where
  congr_ae {f g} : IsSignal f → 0 ≤ f → IsSignal g → 0 ≤ g → f =ᵐ[kappa G] g → E f = E g
  zero : E 0 = 0
  smul {f} : IsSignal f → 0 ≤ f → ∀ c : ℝ≥0, E (c • f) = (c:ℝ≥0∞)^2 * E f
  mul_left {f} : IsSignal f → 0 ≤ f → ∀ z, E (fun x ↦ f (z * x)) = E f
  mul_right {f} : IsSignal f → 0 ≤ f → ∀ z, E (fun x ↦ f (x * z)) = E f
  inv {f} : IsSignal f → 0 ≤ f → E (fun x ↦ f x⁻¹) = E f
  lsc {K} : IsCompact K →
    ∀ (u : ℕ → TimeGroup G → ℝ) (f), IsSignal f → 0 ≤ f → support f ⊆ K →
      (∀ n, IsSignal (u n) ∧ 0 ≤ u n ∧ support (u n) ⊆ K) →
      Tendsto (fun n ↦ ∫ x, ‖u n x - f x‖ ∂(kappa G)) atTop (nhds 0) →
      E f ≤ liminf (fun n ↦ E (u n)) atTop
  conv {f g} : IsSignal f → 0 ≤ f → E f ≠ ∞ → IsSignal g → 0 ≤ g → E g ≠ ∞ →
    E (mulConv (kappa G) f g) ≤ E f * E g
  measure_conv {f g} : IsSignal f → 0 ≤ f → E f ≠ ∞ → IsSignal g → 0 ≤ g → E g ≠ ∞ →
    ∀ (ν : Measure (TimeGroup G)), IsFiniteMeasure ν → (∃ K, IsCompact K ∧ ν Kᶜ = 0) →
      E (measConv ν (mulConv (kappa G) f g)) ≤ ν univ ^ 2 * E f * E g
  submodular (f g : Profile G) (w) : (f ⊔ g).mass < w →
    energyHeight E w (f ⊔ g) + energyHeight E w (f ⊓ g) ≤
      energyHeight E w f + energyHeight E w g
  /-- One summand of the sharp convolution bound (iterable). -/
  add_conv {h f g} : IsSignal h → 0 ≤ h → E h ≠ ∞ →
    IsSignal f → 0 ≤ f → E f ≠ ∞ → IsSignal g → 0 ≤ g → E g ≠ ∞ →
      E (h + mulConv (kappa G) f g) ^ ((1 : ℝ) / 2) ≤
        E h ^ ((1 : ℝ) / 2) + (E f * E g) ^ ((1 : ℝ) / 2)

/-- The energy laws. -/
structure IsEnergy (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop extends Semienergy E where
  cutoff : HasCutoffs E (fun _ ↦ True)
  interp : Interpolates E (fun _ ↦ True)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
