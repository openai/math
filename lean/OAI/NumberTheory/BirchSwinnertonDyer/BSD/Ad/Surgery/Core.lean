module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.ModularCore

/-! # Surgery hypothesis and constants -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
open Set _root_.Filter Filter Topology
open RS CAT RS.Modular MeasureTheory
open scoped UpperHalfPlane

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]

def fee : ℝ :=
  1000 * (1 + Nat.card arena.Cusp + (volume : Measure ℍ).real arena.fund)

lemma fee_pos : 0 < fee := by
  unfold fee
  positivity

/-- Gauge cusp conditions. -/
structure Ready (G : ℍ → X → Y) (p o : X) (O : Y) (δ L : ℝ) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  one_le : 1 ≤ L
  gauge : ∀ τ, ∃ u ∈ 𝓝 τ, W.GaugeOn G u
  period : FinPeriod group G
  range : ∀ τ ∉ arena.tail (L+6), O ∈ Set.range (G τ)
  base : ∀ i (γ : group) (z : ℂ), z.im = 2 → dist (G (γ • arena.tube i z) o) O ≤ δ
  cusp : ∀ i (γ : group), ∃ q,
    dist p q ≤ δ*L ∧ dist o q ≤ δ*L ∧ dist p q ^ 2 ≤ dist o q ^ 2 + δ*L ∧
    ∀ z : ℂ, z.im ∈ Icc (L+2) (L+3) → dist (G (γ • arena.tube i z) q) O ≤ δ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Surgery
