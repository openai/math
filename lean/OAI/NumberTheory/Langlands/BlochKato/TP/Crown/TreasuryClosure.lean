module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Deliver
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Footlights
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A1Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InternalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ShineClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SoundProof
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryDone
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.CallClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.ChoirClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.LighthouseClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.FrostProof
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.KinematicsClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.LowerClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.MasksClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.RCClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.TwinClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.RibbonClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.AcuteClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Show
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Wald.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.ProductionClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalClosure
import OAI.NumberTheory.Langlands.Period.MonodromyClosure

/-! Supplying actors at an ambient site. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Treasury (R : Rates K) : Prop where
  troupe : Troupe R True
  certified : Certified R
  production : Production R
  palette : PaletteAPI K
  forest : Fabric.ForestTheorem
  frost : Fabric.FrostTheorem

open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical

variable [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]

theorem treasury (R : Rates K) [R.Valid] : Treasury R := by
  have pix := Pixel.kit R
  have forest := rigging.forest
  have fr : Fabric.FrostTheorem := Fabric.frostTheorem
  have spray := sprayDone
  have bearing := bearingTheory
  have split := bearingSplit
  have blade := FIN.bladeAPI
  obtain ⟨pal, hitch⟩ := rudder pix.era pix.step pix.voyage
  have cafe : ENV.CafeAPI := ENV.cafeAPI BKF.source
  have fest : FIN.CriteriaAPI K := FIN.criteriaAPI fr pix.receipt ENV.Wald.api
  have cert : Certified R := certify (FIN.acuteAPI fr pix.receipt)
  have m : Morning K :=
    ⟨pix.receipt, shineAPI.soundAPI, CMP.exhibitAPI, Armor.a1Law, spray,
      Launch.calls, Local.choir, Local.lighthouseTheorem⟩
  refine ⟨?_, cert, production pix.era pix.glyph pix.receipt R, pal, forest, fr⟩
  exact ⟨pix, m, cafe, summit R MUL.masksAPI MUL.lowerAPI MUL.kinematics,
    coal R fr pix cafe fest (D1.twinAPI K) (D1.ribbonAPI K),
    tag R fest, cert.delivery⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
