module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Lake
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue

/-!
# Promoting a pigment via its lake
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

abbrev Pigment.banks {D : Cadre K} (p : D.Pigment) (d) : (D.tower d).Banks :=
  fun m _ => p.onBox m d

def weave (D : Cadre K) (p : D.Pigment) : D.Pigment where
  low m _ d r := Subtype.val '' (D.tower d).shore (p.banks d) m r

theorem weave_banks (D : Cadre K) (p : D.Pigment) (d) :
    (D.weave p).banks d = (D.tower d).shore (p.banks d) := by
  funext m _ r
  exact Set.preimage_image_eq _ Subtype.val_injective

def Creek (D : Cadre K) (p : D.Pigment) : Prop :=
  ∀ d, (D.tower d).Creek (p.banks d)

end Studio.Cadre

end OAI.NumberTheory.Langlands.BlochKato.TP
