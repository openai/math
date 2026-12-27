module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Site

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Heater

/-!
# Laws valid at all row charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

variable (F : Type) [Field F] [NumberField F] [Places F]

def code : Set H2.Law :=
  {L | ∀ (v : FPlace F) σ (z : Site v) m, (z.atlas σ m).geo.Obeys L}

theorem warm_code : Warm (code F) := by
  exact Prism.result F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
