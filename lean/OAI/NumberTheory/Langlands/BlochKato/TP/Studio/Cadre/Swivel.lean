module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura

/-! # Choice of common aura data across the arch reconstruction -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

structure Swivel (D : Cadre K) (dye : D.Pigment) where
  P : Packets K
  L : D.Binding P

@[instance_reducible]
def Swivel.aura {D : Cadre K} {dye : D.Pigment} (W : Swivel D dye) (U : Scale.Zoom D.E) :
    Aura K := ⟨D, W.P, W.L, dye, U⟩

end Studio.Cadre
end OAI.NumberTheory.Langlands.BlochKato.TP
