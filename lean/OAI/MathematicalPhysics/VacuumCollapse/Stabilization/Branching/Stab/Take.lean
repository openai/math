module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Turf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Trial fields and stations (core data types)

These definitions are used across much of the calibration. See Hc. The data
capture an experimental setup together with actual values; they participate
in several different systems and we don't attach constraints at the type
level.

A `Take` runs in shrinking chamber I with one repeated tape page, recording
the spacetime wave field and playback slots (including a red frame).
Undetuned setups use `k = 0`. A `Run` adds the expanding chamber E; no tape
or damping there.

Fields use Eulerian global extensions. The physical meaning is on fixed
chambers; the spatial extension is not required to solve an equation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.EAlg

@[ext]
structure Take (θ : Turf) where
  P : ℝ
  scene : Ha.Scene
  damp : He.Damp
  k : ℝ
  cut : ℝ
  rates : Frame.Rates
  tape : Page
  u : Ground (Ten ℝ)
  slots : ℝ → Cusp.Slots θ
  deriving Inhabited

@[ext]
structure Run (θ : Turf) extends Take θ where
  cap : ℝ
  east : Ha.Setup
  xi : Ha.Slots ℝ
  v : Ground (Ten ℝ)
  deriving Inhabited

variable {θ : Turf}

abbrev Take.setup (s : Take θ) := s.scene.setup

def Run.expansion (s : Run θ) : Ha.Scene := s.east.expand s.xi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
