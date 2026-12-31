module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

/-!
# Growing on the header place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- For AV. -/
def sun (d : Desk K) (x : ℕ) (t : ℝ) : ℕ →₀ Pole K :=
  d.zero x + Finsupp.single x (Pole.pin K (t • Pin.base (firstPlace d.S)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
