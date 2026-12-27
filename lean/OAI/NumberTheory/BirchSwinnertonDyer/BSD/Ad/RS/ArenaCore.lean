module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirCore
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Arenas: cofinite actions with controlled ends

Modulo the group action, a compact core and finitely many cusp tubes cover the
surface. Filling these cusps lets us transfer energy estimates from closed
surfaces. Core interface here; results separately.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped ENNReal Real

/-- A free proper action on a Riemann surface with specified ends, working on the
*upstairs* surface R. Use with the standing hypotheses:

```
variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  [T2Space R] [ConnectedSpace R] [SecondCountableTopology R] [Countable Γ]
  [MeasurableSpace R] [BorelSpace R]
``` -/
structure Arena (R Γ : Type) [TopologicalSpace R] [Surface R]
    [Group Γ] [MulAction Γ R] where
  hol (g : Γ) (x : R) : HolAt (g • ·) x
  free (x : R) (g : Γ) : g • x = x → g = 1
  proper (s : Set R) : IsCompact s → {g : Γ | ∃ x ∈ s, g • x ∈ s}.Finite
  Cusp : Type
  [fincusp : Finite Cusp]
  width : Cusp → ℝ
  width_pos (i : Cusp) : 0 < width i
  bottom : ℝ
  one_le_bottom : 1 ≤ bottom
  tube : Cusp → ℂ → R
  ét_tube : ∀ i, ÉtOn (tube i) {z | bottom < z.im}
  delta : Cusp → Γ
  tube_eq {z w : ℂ} (hz : bottom < z.im) (hw : bottom < w.im)
      (i j : Cusp) (g : Γ) :
      g • tube i z = tube j w ↔ i=j ∧ ∃ n:ℤ, w=z+n*width i ∧ g=delta i ^ n
  core {h : ℝ} (hh : bottom < h) :
    ∃ s : Set R, IsCompact s ∧ ∀ x : R, ∃ g : Γ,
      g • x ∈ s ∨ ∃ i z, h < Complex.im z ∧ g • x = tube i z
  escape (s : Set R) (hs : IsCompact s) :
    ∃ h > bottom, ∀ i z, h < Complex.im z → ∀ g : Γ, g • tube i z ∉ s

attribute [instance] Arena.fincusp

section
variable {R Γ : Type} [Group Γ] [MulAction Γ R]
  {M : Type*}

/-- K is a period subgroup of the field f. -/
def IsPeriod (K : Subgroup Γ) (f : R → M) : Prop :=
  ∀ g ∈ K, ∀ x, f (g • x) = f x

/-- f has a finite-index period subgroup. Γ explicit. -/
def FinPeriod (Γ : Type) [Group Γ] [MulAction Γ R] (f : R → M) : Prop :=
  ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧ IsPeriod K f

/-- Strict tiling, unlike ae tiling for a measure. -/
def Tiles (Γ : Type) [Group Γ] [MulAction Γ R] (s : Set R) : Prop :=
  ∀ x : R, ∃! g : Γ, g • x ∈ s

variable [MeasurableSpace R]

/-- K is a period subgroup of μ. -/
def IsPeriodM (K : Subgroup Γ) (μ : Measure R) : Prop :=
  open scoped Classical in
  ∀ g ∈ K, (if h : AEMeasurable (g • ·) μ then
    Measure.mapₗ (h.mk (g • ·)) μ else 0) = μ

/-- If pushforward is defined to be zero outside the a.e. measurable case,
invariance forces each translation in K to be μ-a.e. measurable. This holds
even for μ = 0, since every function is a.e. measurable for the zero measure. -/
lemma isPeriodM_iff {K : Subgroup Γ} {μ : Measure R} :
    IsPeriodM K μ ↔ ∀ g ∈ K, AEMeasurable (g • ·) μ ∧ Measure.map (g • ·) μ = μ := by
  classical
  unfold IsPeriodM
  refine forall_congr' fun g ↦ forall_congr' fun _ ↦ ?_
  by_cases h : AEMeasurable (g • ·) μ
  · rw [dite_eq_left h, Measure.mapₗ_mk_apply_of_aemeasurable h, and_iff_right h]
  · rw [dite_eq_right h]
    constructor
    · intro e
      subst μ
      exact (h aemeasurable_zero_measure).elim
    · exact fun p ↦ (h p.1).elim

end

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  (a : Arena R Γ)

/-- Γ-invariant high tails (use h ≥ bottom). -/
def tail (h : ℝ) : Set R :=
  {x | ∃ i z, h < Complex.im z ∧ ∃ g : Γ, x = g • a.tube i z}

/-- Fundamental strip. -/
def strip (i : a.Cusp) (h : ℝ) : Set ℂ :=
  {z | h < z.im ∧ z.re ∈ Ico 0 (a.width i)}

section
variable [MeasurableSpace R]

structure FundLaw (s : Set R) : Prop where
  measurable : MeasurableSet s
  tiles : Tiles Γ s
  high (h : ℝ) (hh : a.bottom + 1 ≤ h) :
    s ∩ a.tail h = ⋃ i, a.tube i '' a.strip i h
  compact (h : ℝ) : IsCompact (closure (s \ a.tail h))

def fund : Set R := Classical.epsilon a.FundLaw

def fundK (K : Subgroup Γ) : Set R :=
  ⋃ q : Γ ⧸ K, (q.out • ·) '' a.fund

/-- Normalized total mass. For finite-period measures only.
Equals `μ (fundK K) / index` at any normal finite-index period K.
Equals `μ fund` if Γ-invariant.
-/
def total (μ : Measure R) : ℝ≥0∞ :=
  Classical.epsilon fun m ↦ ∀ K : Subgroup Γ, K.Normal → K.FiniteIndex → IsPeriodM K μ →
    m = μ (a.fundK K) / K.index

variable [BorelSpace R] [SecondCountableTopology R]
  {M : Type*} [MetricSpace M]

def energy (c : Charge M) (f : R → M) : ℝ := (a.total (c.mass f)).toReal

/-- Regular finite-period field. Used for comparison to closed energies. -/
structure Reg (f : R → M) : Prop where
  nice : ∀ x, NiceAt f x
  bound : Bornology.IsBounded (range f)
  per : FinPeriod Γ f
  finite : a.total ((dir M).mass f) < ∞
end

section
variable (K : Subgroup Γ) [K.Normal]

def mult (i : a.Cusp) : ℕ := orderOf (QuotientGroup.mk (a.delta i) : Γ ⧸ K)
def period (i : a.Cusp) : ℝ := a.mult K i * a.width i

def qparam (i : a.Cusp) (z : ℂ) : ℂ :=
  Complex.exp (2 * π * Complex.I * z / a.period K i)

def radius (i : a.Cusp) : ℝ := Real.exp (-(2 * π * a.bottom / a.period K i))

/-- Compactification at a finite normal level. Existentially available;
clients can parametrize results by any such filling. -/
structure Filling where
  X : Type
  [metric : MetricSpace X]
  [surface : Surface X]
  [goodMetric : GoodMetric X]
  [compact : CompactSpace X]
  [connected : ConnectedSpace X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  proj : R → X
  ét_proj : ∀ x, ÉtAt proj x
  proj_eq {x y} : proj x = proj y ↔ ∃ g ∈ K, g • x = y
  disk : a.Cusp → Γ → Chart X
  disk_source (i g) : (disk i g).source = ball 0 (a.radius K i)
  disk_q (i g) {z : ℂ} (hz : a.bottom < z.im) :
    disk i g (a.qparam K i z) = proj (g • a.tube i z)
  ends : (range proj)ᶜ = {x | ∃ i g, x = disk i g 0}
  center_eq (i j g h) : disk i g 0 = disk j h 0 ↔
    i = j ∧ ∃ n : ℤ, g * a.delta i ^ n * h⁻¹ ∈ K

attribute [instance] Filling.metric Filling.surface Filling.goodMetric Filling.compact
  Filling.connected Filling.meas Filling.borel

end
end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
