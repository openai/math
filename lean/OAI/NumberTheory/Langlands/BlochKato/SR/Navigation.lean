module

public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceAPI
import OAI.NumberTheory.Langlands.BlochKato.Ripe
import OAI.NumberTheory.Langlands.BlochKato.SR.Walking

/-! # Legendre transfer -/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

public theorem navigation [HS.TraceAPI] : Navigation := by
  constructor
  · intro ι _ _ R G _ _ _ _ _ _ _ _ B A E q hq _ compat h P hp hz
    exact h.ripe compat hp hz
  · intro ι _ _ R _ L h
    obtain ⟨A⟩ := h.armada
    obtain ⟨w,r,-⟩ := A.sighting
    exact ⟨w,r⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
