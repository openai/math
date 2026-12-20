module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.EnergyInput
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SystemClosed

/-! Adapter: optimizer properties used in adaptive swing. -/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

public theorem energyInput : EnergyInput where
  optimizes {B v L} _ {d} h := by
    intro D hd f
    have g := (h.testPD hd).charge f zero_le_one
    exact ⟨(h.adm_testPD hd).mp ((Deg.adm_charge ..).mp g.adm_opt), g.full, g.opt_cut⟩

end OAI.NumberTheory.BSD.RADCOM.Orchard
