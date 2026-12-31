module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI

/-!
# Explicit pre-solution data at a station

View the statistical construction of a master algorithm (V.D4) as
a fixed recipe that we can run at *any* station. We retain only a few
parameters here. All other choices are hidden in the tape; their
compatibility matters when comparing the recipes (e.g., taking
nearby frequencies) but needn't figure in basic notions such as the
station candidate.

This cut is before hypotheses such as applicability of the estimates,
regularity budgets, calibration, etc. In particular each station
algorithm is independent of those budgets and which edge is using it.

The frequency-frequency comparison will not rely on any (strong)
continuity of this choice. Even the dimensions of the noise spaces can
change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Studio

open Stat Stat.D

/-- Noise labels determined by one real frequency. -/
abbrev Slot (n : ℝ) := Bool × Fin (⌈n ^ 12⌉₊ + 1)

abbrev Roll (n : ℝ) := Slot n → ℝ

/-- Shared recipe. The chart specifies aperture and time parameters;
`P` is the period to realize. The exponents are universal. -/
class Tape where
  ag : ℝ
  δ : ℝ
  goodAg : GoodAg ag
  goodDelta : GoodDelta ag δ
  engine (n : ℝ) (c : Chart) (P : ℕ) : Err.Engine (Slot n)

abbrev Tape.master [Tape] (n : ℝ) (c : Chart) (P : ℕ) : Master (Slot n) :=
  (Tape.engine n c P).master n

end Studio
end

open Stat Stat.D Studio Render

/-- Resulting oscillatory field map on the input space of the closure. -/
def poster [Tape] (n : ℝ) (t : Tune) (c : Chart) (d : Core) (P : ℕ)
    (ω : Roll n) (y : Y) : Tensor :=
  (Tape.master n c P d (crop (cropFreq n t.beta) y)).X n ω

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
