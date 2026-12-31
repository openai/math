module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Paint

/-!
# Painting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

@[instance_reducible]
def Fixed.stage (S : Fixed K) : Stage K where
  P := S.P
  b := S.b
  E := S.E
  spools := {
    F := fun U => S.P.paint S.b (S.X U)
    map := fun f => Lens.map (S.map f)
    goes := fun f => S.P.goes_paint _ _ (S.goes f)
    map_id := fun U => by rw [map_id]; exact Lens.map_id
    map_comp := fun g f => by rw [map_comp]; exact Lens.map_comp ..
    map_add := fun f g => by rw [map_add]; exact Lens.map_add_hom ..
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
