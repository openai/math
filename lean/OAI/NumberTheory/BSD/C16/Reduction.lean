module

public import OAI.NumberTheory.BSD.Case
public import OAI.NumberTheory.BSD.C16.AnalyticDef
public import OAI.NumberTheory.BSD.C16.EPS

import OAI.NumberTheory.BSD.C16.Normalize

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C16

class Extraction : Prop where
  points : (X : Case) → AnalyticInput X.E X.a → HasPoints (ShaFiniteness.Defined X.E ⊥) X.a

theorem eps [Extraction] [EstablishAnalyticInput] : EPS := by
  constructor
  intro E hE L hL a pos order
  obtain ⟨G, ⟨e⟩, h⟩ := BSD.C16.normalize E
  rw [h] at hL
  exact (Extraction.points ⟨G, a, pos⟩
    (EstablishAnalyticInput.step G a L hL order)).transport e

end OAI.NumberTheory.BSD.C16
