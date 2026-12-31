module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Glaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery

/-!
# Extra accuracy check on the bus

The earlier wires provide real readers for the soft metric, macroscopic
active token metric, effective density and optical graph, and plate target.
Here we add the checkpoint item for extra accuracy in the sleeve region,
using one more reader for aperture detection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

open Keel Ultra T.Glide

variable [Request] [Design] [Forecast]

/-- Real aperture detector. -/
class Weathercheck where
  away : Ann ℝ → Almanac ℝ → (Fin 4 → ℝ) → Prop
  screen [Zoom] {b : Ann K} {s : Slip} {w}
      {r : Hy (Ann ℝ)} {a : Hy (Almanac ℝ)}
      (h : Scope b s w) (k : Clock b s r a) :
    Screen b s (away r a)

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Plate.Gallery] [Warden.Home] [Bowl.Glaze] [Weathercheck]

/-- Accuracy at the sleeve. -/
def sleeveCheck (d : Input) (t s : Bus) : Prop :=
  SureR d.hall.ann d.almanac (Warden.Home.bed d s) t.ga
    (Bowl.Glaze.read d s) (Plate.Gallery.target d.hall d.almanac s)
    (Weathercheck.away d.hall.ann d.almanac)

stage_check sleeveCheck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
