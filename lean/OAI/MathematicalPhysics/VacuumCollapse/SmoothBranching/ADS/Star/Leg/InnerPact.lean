module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg.SkyTranspose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Programmed

/-!
# Diary alignment

Coordinate the singular seed of the reflecting theorem with the
programmable examples of the asymptotically flat theorem. We can have
the same presets and even the same seed (data up to scaling and smooth
reparametrization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg

set_option autoImplicit false
@[expose] public section

def HasDiary (l : Leg) (r : ℕ) (f : Firmware) (s : Script) (w : Obs.Dials) : Prop :=
  ∃ d, Last.Diary r f s w d ∧ l.Transposes d

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg
