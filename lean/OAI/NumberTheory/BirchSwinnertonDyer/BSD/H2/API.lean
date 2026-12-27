module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Arrival
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Launch

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open P2.Count (Scale)

/-- Recenter pre-anchor data if generic finite-height points are dense. -/
public theorem recenter {P : Places} {G : Rig} {σ : Scale} (B : PRE P G σ)
    (hd : ∀ A : G, Dense {x : B.gen.pt A | B.h x ≠ ⊤}) :
    ∃ (H : Rig) (C : Anchored P H σ), Nonempty (Recenter B C) := by
  exact Recenter.Pin.reduce B hd (Recenter.Pin.course B hd).travel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
