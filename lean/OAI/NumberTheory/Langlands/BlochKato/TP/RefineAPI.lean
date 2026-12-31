module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Little
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotShape
public import OAI.NumberTheory.Langlands.BlochKato.TP.YPrism

/-!
# Refining torsion wall branches along a change of division level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED Slot Pad

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases] {h : V → ℝ} {w : Widths}

def Slot.Turn.coarsen (g : Turn V) (n : ℕ) : Turn V :=
  { g with u := n • g.u, v := n • g.v, w := n • g.w }

/-- Coarse wall dominated by fine wall. In particular on pulses by
`Shape.Dominated.pulse_le`. -/
def Refines (W : World (Chart.little K) w h) : Prop :=
  ∀ g : Turn V, 0 < h g.w → ∀ n : ℕ, 0 < n → ∀ t,
    (((g.coarsen n).wall W.m).shape W.B (n • t)).Dominated ((g.wall W.m).shape W.B t)

end OAI.NumberTheory.Langlands.BlochKato.TP
