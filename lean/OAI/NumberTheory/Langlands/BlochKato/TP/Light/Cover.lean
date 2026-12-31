module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog

/-!
# Light: coupon for x-mark from y-pole

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

def coin (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (v : Place ℚ) (h : ℝ) : Pole K :=
  Pole.pin K (h • Pin.base v)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def Covered (F : Profile K) (a b : Pole K) : Prop :=
  ∀ R : Rates K, ∃ r,
    R.catalog.PulseGuard (F,0) (0,Pi.single false a) (0,Pi.single true b) r

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
