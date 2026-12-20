module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Dynamics
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.EnergyInput
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Retention
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Threshold
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Growth
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Recover
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Greatest
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Complete
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Static
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PathExist

/-! Assembly of the swing theorem -/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy
universe uI uL

public theorem swing [Dynamics.{uI,uL}] [Retention.{uI,uL}]
    [EnergyInput.{uL}] [AdvancedEI.{uL}] : Swing.{uI,uL} where
  produce {B v O C} _ _ _ _ {I} _ _ {π K γ n τ} h hK hπ Z hZ := by
    obtain ⟨A, rfl, hw, ⟨W⟩⟩ := hπ
    obtain ⟨P, h0, hn, reflect, see⟩ := h.basic.hasPaths W.stage (Set.range W.lifts)
      W.finite.countable (by rintro _ ⟨t, rfl⟩; exact W.fresh t) Z hZ
    obtain ⟨H⟩ := h.basic.hull P
    have pulse := Dynamics.pulsates H h reflect
    have g := Path.Hull.best h.basic pulse
    have hs := g.system
    have hb := Threshold.bound g pulse (EnergyInput.optimizes hs)
    exact ⟨P, H.band h.basic, see,
      ⟨g.lanes, AdvancedEI.threshold hs O.euler_symm hb⟩, g.recovery,
      Retention.strong hK hw W h0 (fun t => hn _ ⟨t, rfl⟩) g⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
