module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef.Peg

/-!
# Primitive gauges on rectangle pulses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Cadre

/-- Rectangle pulse gauges (data). -/
structure Pigment (D : Cadre K) where
  low (m : ℕ) [NeZero m] (d : ℕ →₀ Pole K) (r : ℝ) : Set (D.M (Coef.pair m))

def Pigment.onBox {D : Cadre K} (p : D.Pigment) (m : ℕ) [NeZero m]
    (d : ℕ →₀ Pole K) (r : ℝ) : Set (D.X (Coef.pair m) d) :=
  Subtype.val ⁻¹' p.low m d r

end Cadre

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
