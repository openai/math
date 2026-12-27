module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public section

variable (R : Realization)

theorem symm_maps_jet [R.World] (g D i p tag a x t) :
    (R.symm g).Maps (R.jet D i p tag a x t)
      (R.jet (Box.reindex (g none) D) (g none i) p tag a x t) := by
  exact R.world_heavy.symm_maps_jet g D i p tag a x t

theorem symmUp_maps_jet [R.World] (g D i p tag a x t) :
    (R.symmUp g).Maps (R.jet D i p tag a x t).up
      (R.jet (Box.reindex (g none) D) (g none i) p tag a x t).up :=
  (R.symm_maps_jet g D i p tag a x t).up

theorem transport_world [R.World] : R.Transport := by
  exact R.world_heavy.transport

instance [R.World] : R.Transport := transport_world R

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
