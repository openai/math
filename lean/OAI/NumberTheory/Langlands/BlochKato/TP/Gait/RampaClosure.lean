module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaAPI
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Budget
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Perform
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Viaduct
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.RampaClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Resonates
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Coach
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Clock
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Mesh.Ground

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open scoped Echo.High

open Scale Studio

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

theorem gait {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K] (R : Rates K) [R.Valid] : API R := by
  have kit := Pixel.kit R
  have pal := (rudder kit.era kit.step kit.voyage).1
  have forest := Fabric.forestTheorem
  have wing := Wing.wing kit.era
  refine {
    forest := forest
    glyph := kit.glyph
    era := kit.era
    palette := pal
    performing B _ _ _ := B.performing Digit.viaduct
    compact d _ _ B T _ _ r := d.gear_compact B T r
    chart := chart wing
    journey ch sa pl B T U bat := ?_ }
  have endorse := B.endorsed T ch.equipped ch.ok
  have play : B.Performing T U _ R bat.a.toShines := B.performing Digit.viaduct _
  exact journey wing Echo.echoAPI kit.glyph sa pl B T U bat play
    (Mesh.ground (fun _ _ => (ch.equipped.rect _).toRect) endorse.toSounds)
    (fun st => Desk.resonates _ B T U bat _ sa pl endorse st play)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
