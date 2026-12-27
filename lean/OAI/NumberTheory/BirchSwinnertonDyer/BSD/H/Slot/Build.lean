module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.PaneImpl.PaneImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.FleetImpl


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

variable {σ : Scale} {F : Level} {A : Plan σ F} {L : Lens A} {t : Tariff}

theorem Ready.harbor (h : Ready L t (prism σ)) : Nonempty (Harbor A t) := by
  exact PaneImpl.harbor h

theorem Harbor.fleet (H : Harbor A t) : Nonempty (Fleet A t) := by
  exact FleetImpl.fleet H

theorem Ready.fleet (h : Ready L t (prism σ)) : Nonempty (Fleet A t) :=
  h.harbor.elim Harbor.fleet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
