module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Assembly

-- internal

/-!
# Actual and host pair

Finished exterior fields; estimate sheet (proved in `Export`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair

set_option autoImplicit false

open ER Cyl
open Dressing -- internal

def actual [Epoch] [Cur] : Side → TenF := /-impl-/ emit pilot
def host [Epoch] [Cur] : Side → TenF := /-impl-/ mellow pilot
def pad [Epoch] [Cur] : ℝ := /-impl-/ deck.pad

@[expose] section
variable [Epoch]

def chamber [Cur] : Side → Set (X 4)
  | .inner => {x ∈ tube 1 | 0.5 ≤ startX .inner x}
  | .outer => tube 1

structure Sheet : Prop where
  aperture : Cv pad 0 ∧ H.Mag 0 pad ∧ Ev (0 < pad)
  actual_smooth (s : Side) : Smooth (actual s)
  host_smooth (s : Side) : Smooth (host s)
  band (s : Side) : (View.all H _).Band 0 5 0 (actual s)
  host_band (s : Side) : (View.all H _).Band (Epoch.num 26_500_000) hostX 0 (host s)
  low (s : Side) (x : ℋ (X 4)) : ordinary.Sym (Epoch.num 26_500_000) (host s) x 1 1
  match_host (s : Side) :
    (View.of H (tube 1)).Low (Epoch.num 26_500_000) (-0.03) (host s - station.g s)
  match_actual (s : Side) : (View.of H (tube 1)).Bd (-0.03) (actual s - station.g s)
  tension (s : Side) :
    (View.of H (chamber s)).Bd (-0.03)
      ((stationX s).C (actual s) - (stationX s).C (host s))
  overlap (s : Side) :
    (View.of H over).Null (actual s - pullTen (cross s) (actual s.other))
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair
