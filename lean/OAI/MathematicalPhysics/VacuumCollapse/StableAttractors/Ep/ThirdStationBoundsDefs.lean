module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Ordinary estimates on installed station

On both closed tubes and on the global temporal extensions.
No small-scale splitting needed to these orders.

* inner, nearLevel; outer, farLevel
* Good bundles both, at the lower level
* wide: workflow for ray extensions
* frame vars and fixed auxiliary fields too

Established (Usually) in `StationBounds` from the station installation API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

open scoped Accelerate FastAdditive

noncomputable section
set_option autoImplicit false

open Set Cyl Station

@[expose] public section

def stationLevel [Epoch] : Side → ℕ
  | .inner => nearLevel cfg
  | .outer => farLevel cfg

class StationBounds [Epoch] : Prop where
  flat_good : Cyl.Good (farLevel cfg) flatStation.G
  good : Ev (Cyl.Good (farLevel cfg) station.G)
  G (s : Side) (x : ℋ (X 4)) : Ev (x ∈ tube 1) →
    ordinary.Sym (stationLevel s) (station.G s) x (fun _ => 1) 1
  g (s : Side) (x : ℋ (X 4)) : Ev (x ∈ tube 1) →
    ordinary.Sym (stationLevel s) (station.g s) x (fun _ => 1) 1
  safe (s : Side) (x : ℋ (X 4)) : Ev (x ∈ tube 1) →
    ordinary.Safe {g | Temporal g} (station.G s x)

  wide_cv (s : Side) (x : ℋ (X 4)) (y : X 4) : Cv x y →
    CvJet (farLevel cfg) (station.wide s) x (flatStation.wide s) y
  wide (s : Side) (x : ℋ (X 4)) :
    ordinary.Sym (farLevel cfg) (station.wide s) x (fun _ => 1) 1
  wide_safe (s : Side) (x : ℋ (X 4)) :
    ordinary.Safe {g | Temporal g} (station.wide s x)
  wide_regular (s : Side) : ∃ C : ℝ, Ev (Ray.Regular (station.wide s) C)

  slots (t : ℋ ℝ) : ordinary.Sym (nearLevel cfg) station.slots t (fun _ => 1) 1
  pose (t : ℋ ℝ) :
    ordinary.Sym (nearLevel cfg) (fun r => (station.frame r).1) t (fun _ => 1) 1
  pose_safe (t : ℋ ℝ) : ordinary.Safe {z : Source.Pose cfg | z.Valid} (station.frame t).1

  aux (s : Side) (x : ℋ (X 4)) : Ev (x ∈ tube 1) →
    ordinary.Sym ⊤ (station.par s).base.a x (fun _ => 1) 1
  source (s : Side) (x : ℋ (X 4)) : Ev (x ∈ tube 1) →
    ordinary.Sym ⊤ (station.par s).f x (fun _ => 1) 1
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
