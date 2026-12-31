module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalAtSlotAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Fair.AtSlotProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup

/-! # Renewal closure: AtSlotAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

theorem AtSlotAPI.proof : AtSlotAPI := by
  let := SetupPricesAPI.proof
  let := SlotMoverAPI.proved
  let := Jet.SetupAPI.proved
  exact ⟨fun h _ _ _ hg => h.fair.slotFacts (fun _ => h.form) hg⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
