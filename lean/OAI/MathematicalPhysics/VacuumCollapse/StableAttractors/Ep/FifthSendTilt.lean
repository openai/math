module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Trio.ScreenTrio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSightKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine

/-!
# Compatible split parameters

At nominal outgoing momentum and print vertex, we give a box of
allowed split parameters. These have good directions on both beams
with the already fixed sending screens. The criterion `TiltKit.dir`
allows the directions to move slightly, to cover splits computed away
from the vertex.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

/-- Reference frequency split at the vertex, outgoing axial. -/
@[expose] def baseTrio [Cur] (l : Loom) : Trio :=
  (print0 l.sender 0, (sight (l.beam false)).cov 0, (sight (l.beam true)).cov 0,
    Ray.cov (print0 l.sender 0) 0 (X.cons (-1) 0))

/-- Reference modulation direction in labels. -/
@[expose] def baseDir [Cur] (l : Loom) (xy : X 2) (b : Bool) : X 3 :=
  (labelRows (l.beam b) 0).mv ((baseTrio l).part xy b)

private def samples (i : Fin 3) : X 2 :=
  ![0.02, (9 + i.val : ℝ) / 500]

private def clearance [Cur] (l : Loom) (xy : X 2) : ℝ :=
  min |baseDir l xy false 1| |baseDir l xy true 1|

private def choiceXY [Cur] (l : Loom) : Fin 3 :=
  Classical.epsilon fun i =>
    ∀ j, clearance l (samples j) ≤ clearance l (samples i)

/-- Center of an allowed box. -/
def tiltXY [Cur] (l : Loom) : X 2 := samples (choiceXY l)

/-- Common box radius. -/
def tiltRadius : ℋ ℝ := slopeBias

/-- A box of splits; throughout, good modulation directions even up to scaling
and power-small perturbations. -/
class TiltKit : Prop where
  mag : K.Mag 0 tiltRadius
  pos : Ev (0 < tiltRadius)
  box : Ev (∀ l xy, ‖xy - tiltXY l‖ ≤ tiltRadius → Trio.Box xy)
  regular {l : ℋ Loom} (hl : Ev (l ∈ looms)) : Trio.Regular K (baseTrio l)
  dir {l : ℋ Loom} (hl : Ev (l ∈ looms)) {xy : ℋ (X 2)}
    (hx : Ev (‖xy - tiltXY l‖ ≤ tiltRadius)) {u : ℋ ℝ} (hu : K.Mag 0 u)
    {b : Bool} {f : ℋ (X 3)} (hf : K.Fine 0 (f - u • baseDir l xy b)) :
    Loom.GoodDir l b f

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
