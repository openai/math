module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondCfg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneKnob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutPick

-- internal

/-!
# The uncut construction (EUncut): field names

Uncut solutions depend on tuning parameters ("knobs"); these definitions name
the respective fields as families. See also `Tuned` for their values at the final
parameter choice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

variable [Epoch]

/-- Periodic frame of the uncut host. -/
def uframeOn : ℋ (Knob → ℝ → Source.Frame cfg) := /-impl-/
  fun k => (Studio.draft k).frame

/-- Chart, aligned to Eulerian. -/
@[expose]
def chartOn : ℋ (Knob → X 4 → X 4) :=
  fun k => Source.chart (fun t => (uframeOn k t).1)

/-- Inverse chart. -/
@[expose]
def chartInvOn : ℋ (Knob → X 4 → X 4) :=
  fun k => Source.unchart (fun t => (uframeOn k t).1)

/-- The uncut host, Eulerian, using a low-order stable extension off the wedge. -/
def gHostOn : ℋ (Knob → ER.TenF) := /-impl-/
  fun k => Studio.globalHost (Studio.draft k)

/-- The uncut field: host plus all ribbons. -/
def gUOn : ℋ (Knob → ER.TenF) := /-impl-/
  fun k => gHostOn k + Studio.waves k (Studio.draft k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
