module

public import OAI.NumberTheory.Langlands.BlochKato.Views
public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Valid

/-!
# Workshop sights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Kit

structure Sights (K : Kit F) : Prop where
  eyes : K.Eyes
  rel (z) : K.Window (K.radar.rel z).scope
  axis (i) {p} (hp : p ∈ B.good) (z) : K.Window (K.radar.axis i p z).scope
  ray {p} (hp : p ∈ B.good) {s} (hs : 0 < s) (z) : K.Beam (K.radar.ray p s z)

class ViewsAPI : Prop where
  ok {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
    {K : Kit F} : K.Valid → K.Sights

variable [ViewsAPI] {K : Kit F}

theorem Valid.sights (h : K.Valid) : K.Sights := ViewsAPI.ok h

theorem Valid.eyes (h : K.Valid) : K.Eyes := h.sights.eyes

end Kit

end OAI.NumberTheory.Langlands.BlochKato
