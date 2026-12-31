module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura

/-!
# The pigment on the signed system
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Aura

variable (A : Aura K)

/-- On rectangular twists, the raw pigment transported through the binding.
Also defined elsewhere, junk there. -/
def mist (m : ℕ) [NeZero m] (d : Paint K) (r : ℝ) : Set (A.fixed.M (Coef.pair m)) :=
  A.L.ink _ '' A.dye.low m d.1 r

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
