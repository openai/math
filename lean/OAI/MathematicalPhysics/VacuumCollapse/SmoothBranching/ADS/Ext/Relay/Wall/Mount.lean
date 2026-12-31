module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Roof primitive and selections for the wall
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

def mount (p : ℝ) : Mount where
  r := rooflet p
  k := roofK p

theorem mount_ok {p : ℝ} (hp : 0 < p) : (mount p).OK where
  models := fun [_] => roofK_models hp
  lips := rooflet_lips hp
  upper _ := min_le_left ..

/-! ## Selections -/

/-- Record using this roof primitive. -/
class Mounts [Grain] [Peaks] : Prop where
  eq : Peaks.wall = mount Grain.p

variable [Request] [Design] [Forecast]

/-- The wall's piece of the relay. -/
class Show where
  piece : Piecework

class Fit [Show] [PiecerAll] : Prop where
  eq : Piecer.piece .wall = Show.piece

variable [Block]

/-- A margin of smallness for wall geometry.
We first prepare both the grain and the later smallness
requirement; then allow invoking this at a chosen grain. -/
class Favor where
  grants : Grain → Margin → Prop
  preparation : PreGrains (fun g => Prepares (grants g))

class ReadyFavor [Favor] [g : Grain] : Prop where
  preparation : Prepares (Favor.grants g)

class Honored [Favor] [g : Grain] [m : Margin] : Prop where
  ok : Favor.grants g m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
