module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# The synthetic stage

The low-level data shared by the synthetic transfer arguments.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

structure Stage (K : Type) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] where
  P : Packets K
  b : ℕ → ℝ
  E : Point
  spools : Spools E.R (Paint K)

namespace Stage

variable {K : Type} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (S : Stage K)

abbrev F := S.spools.F
noncomputable abbrev bed := S.P.bed S.b

end Stage
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
