module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CatalystAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CatalystCore
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StarClosure

/-!
# Catalyst closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio Studio.Fabric Pixel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
  [ForestTheorem] [PaletteAPI K] [HitchAPI K]

theorem catalyst (era : EraAPI K) (glyph : GlyphAPI K) : CatalystAPI K := by
  have := stellar era
  exact catalyst_core glyph

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
