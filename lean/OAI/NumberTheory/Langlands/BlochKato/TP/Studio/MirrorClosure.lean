module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Basin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin.Glint
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Basin.Vertical
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.FrostProof

/-!
# Reflection wrapper
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

public theorem mirror (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [RawPortal] [Bar.Portal] (h : Point.Completion) : Mirror K := by
  have dew (E : Point) : Nonempty (Dew E) :=
    h _ _ _ _ (by simp) (by simp)
  constructor
  · intro _ _ E _ _ _ _ _ basin
    exact basin.glint (dew E).some Fabric.frostTheorem
  · intro _ _ E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hy hz
    exact Packets.Basin.vertical (dew E).some hx hy hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
