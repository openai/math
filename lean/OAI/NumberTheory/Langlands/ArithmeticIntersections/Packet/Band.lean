module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.MPZoom

/-!
# Bands and knee cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set Filter Langlands.TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {α ι : Type}

/-- A band about a fixed location `z`: profile `f` contained in a
strip tending to thin at z, and almost filling it. Track using strip
mass `m`. -/
structure Band (l : Filter α) (z : TimeGroup G) (f : α → Profile G) (m : α → ℝ) :
    Prop where
  jordan : ∀ᶠ a in l, (f a).Jordan
  outer : ∃ b : α → Strip G, Tendsto b l (thin z) ∧
    ∀ᶠ a in l, f a ≤ (b a).profile ∧ (b a).mass = m a
  mass : Tendsto (fun a => (f a).mass / m a) l (𝓝 1)

/-- A pair of cuts with limits, leaving widths at least the knees. -/
structure Knee (l : Filter α) (z : TimeGroup G) (m : α → ℝ) (d e : ℝ)
    (X Y : α → MP G ι) (X₀ Y₀ : MP G ι) : Prop where
  tendsto_left : Tendsto X l (𝓝 X₀)
  tendsto_right : Tendsto Y l (𝓝 Y₀)
  left : ∀ᶠ a in l, scale z * m a ≤ d - (X a).mass
  right : ∀ᶠ a in l, m a ≤ e - (Y a).mass

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
