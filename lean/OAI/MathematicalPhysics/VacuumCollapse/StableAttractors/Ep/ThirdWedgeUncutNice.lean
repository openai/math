module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutFields

/-!
# Local smoothing for actual optics

Nice versions of the raw uncut fields (`Fields`). Smoothness, accuracy
and equation estimates: `Host`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

/-- Smoothed uncut host. -/
def gHostNiceOn : ℋ (Knob → ER.TenF) := fun k => narrow (gHostOn k)

/-- Smoothed uncut total metric. -/
def gUNiceOn : ℋ (Knob → ER.TenF) := fun k => narrow (gUOn k)

/-- For a literally smooth chart, we smooth the frame data. -/
def uframeNiceOn : ℋ (Knob → ℝ → Source.Frame cfg) :=
  fun k t => gloss (fun z => uframeOn k (z 0)) (X.cons t 0)

def chartNiceOn : ℋ (Knob → X 4 → X 4) :=
  fun k => Source.chart (fun t => (uframeNiceOn k t).1)

def chartInvNiceOn : ℋ (Knob → X 4 → X 4) :=
  fun k => Source.unchart (fun t => (uframeNiceOn k t).1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
