module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchIFacts

/-!
# Wave launches

Input for exact chamber I after preparing a launch datum ('successfully
lifted launch'). A wave request is a choice for each launch of Cauchy data
for the interior evolution. Here we specify:
* gauge/constraint/launch-compatibility requirements;
* performance — that our actual field is given deterministically, row by row,
  by the preselected worker.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter PDE PDE.Ein Interior Interior.Service

def Interior.Request.physVel (r : Request) (x : V 3) : Mat 4 4 :=
  r.e x - (2:ℝ) • r.d x

structure WaveOK [BaseStation] [BiSeries] [Scene] [BiGauge]
    (n : ℕ) (lam : ℝ) (d : Data) (r : Request) : Prop where
  ready : Interior.Ready n r
  lam_eq : r.lam = lam
  sliced : ∀ x ∈ inputDisk, Sliced (r.d x)
  constrained : ∀ x ∈ disk, ConstrainedAtΛ lam (slice BiGauge.i 0) r.d r.physVel x
  data : ∀ x ∈ disk, (dataH r.d x, dataK r.d r.physVel x) = d x

class WaveRequest where
  req : ℕ → Request

open WaveRequest

class WaveLaunch [Run] [BaseStation] [BiSeries] [Scene] [BiGauge] [WaveRequest] : Prop where
  ok : ∀ᶠ n in atTop, WaveOK n (Run.lambda n) (Run.d n) (req n)

class IPerformance [WaveRequest] [Service] [IField] : Prop where
  iEq : ∀ n, IField.i n = (run n (req n)).u
  cEq : ∀ n, IField.c n = (run n (req n)).c

class IMargin [IZone] [Service] : Prop where
  le : IZone.a ≤ margin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
