module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Paid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arch

/-!
# Archimedean rigidity on a pair of colors

This file sets up the input. The colors are `false` (+) and `true` (−).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

structure Local (μ : Measure ℝ) : Prop where
  finite {s} : IsCompact s → 0 ∉ s → μ s < ∞
  zero : μ {0} < ∞

/-- Composition for closed intervals, away from time zero. -/
def Compose (μ : Bool → Measure ℝ) : Prop :=
  ∀ (i j : Bool) (a b c d : ℝ), a ≤ b → c ≤ d →
    0 ∉ Icc a b → 0 ∉ Icc c d → 0 ∉ Icc (a+c) (b+d) →
    Disjoint (Icc a b) (Icc (a+c) (b+d)) →
    min (μ i (Icc a b)) (ENNReal.ofReal (Real.exp a) * μ j (Icc c d)) ≤
      μ (i ^^ j) (Icc (a+c) (b+d))

def rate : Bool → ℝ → ℝ
  | false => idDensity
  | true => conjDensity

def ideal (i : Bool) : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (rate i t)

def Scaled (s : Set ℝ) (i : Bool) (μ : Measure ℝ) (c : ℝ) : Prop :=
  μ.restrict s = ENNReal.ofReal c • (ideal i).restrict s

variable {Ω : Type*} [MeasurableSpace Ω]

structure Tint (P : Measure Ω) where
  clean : Set ℝ
  clean_meas : MeasurableSet clean
  clean_pos : clean ⊆ Ioi 0
  clean_full : ∀ᵐ t ∂volume, 0 < t → t ∈ clean
  clean_near : ∃ δ > (0:ℝ), Ioo 0 δ ⊆ clean
  μ : Ω → Bool → Measure ℝ
  loc (ω i) : Local (μ ω i)
  meas (i) {s} : MeasurableSet s → Measurable (fun ω => μ ω i s)
  finite (i) {s} : IsCompact s → 0 ∉ s → (∫⁻ ω, μ ω i s ∂P) ≠ ∞
  mean (i) {s} : MeasurableSet s → s ⊆ clean →
    (∫⁻ ω, μ ω i s ∂P) = ideal i s
  comp : ∀ᵐ ω ∂P, Compose (μ ω)
  reflect : ∀ᵐ ω ∂P, ∀ c,
    Scaled clean false (μ ω false) c → Scaled (-clean) false (μ ω false) c

lemma rate_nonneg (i t) : 0 ≤ rate i t := by
  cases i
  · exact idDensity_nonneg t
  · exact (conjDensity_pos t).le

lemma measurable_rate (i) : Measurable (rate i) := by
  cases i
  · exact measurable_idDensity
  · exact continuous_conjDensity.measurable

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
