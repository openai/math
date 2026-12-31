module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette

/-!
# A large narrow seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

structure Heavy (m : ℝ) (e : Seam K) : Prop where
  narrow : ∃ c h, e.Sash (c-0.01) (c+0.01) h
  leaf : m ≤ (turn e).mass

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
