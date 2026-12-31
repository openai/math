module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Vestment
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.VestmentCore
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.MailClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Star
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.AmberClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InternalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StarClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Supply
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.WalletClosure

/-!
# Production for Advent
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem vestment [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] : Vestment R := by
  have pix := Pixel.kit R
  have forest := rigging.forest
  obtain ⟨palette,hitch⟩ := rudder pix.era pix.step pix.voyage
  have mail := Armor.mailLaw
  have wall := wallet K
  have star := stellar pix.era
  have star' := sheerStar pix.era
  have sharp : BeaconSharpAPI K := beaconSharp
  have supply := Arc.openSupplyAPI
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ad
  exact vestment_core (supply := supply) pix.receipt pix.glyph (Regen.regenAPI K) amberLaw _ ad

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
