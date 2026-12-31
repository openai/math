module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.GlyphAPI.Glyph
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ReceiptAPI.Receipt
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Enamel.Jewel
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A2Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.WalletClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Catalyst
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Supply

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem production [ArtinContact K] [Fabric.ForestTheorem] [PaletteAPI K] [HitchAPI K]
    (era : Pixel.EraAPI K) (glyph : Pixel.GlyphAPI K) (receipt : Pixel.ReceiptAPI K)
    (R : Rates K) : Production R := by
  have := Arc.openSupplyAPI
  exact Enamel.manufacture {
    armor := Armor.a2Law
    wallet := wallet K
    catalyst := catalyst era glyph
    regen := Regen.regenAPI K
    beacon := beaconOpen
  } receipt

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
