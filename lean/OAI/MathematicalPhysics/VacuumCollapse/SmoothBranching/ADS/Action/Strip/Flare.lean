module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Data

/-!
# Leading strip force

Activating an auxiliary metric variation `ℓ` on the short strip has a very
simple leading Cartan defect, the exterior derivative of the taper wedged
with the relevant phase components. In `ℓ` we use a direct metric lift,
so the potential is zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years
open scoped FastInstances FastInstances.Normed
open CEFE

/-- Flux coefficient in Cartan residuals from tapering the no-potential lift. -/
def instant (v : Phase) : Res :=
  (0, w11 (fun t x => t • x) (ESU.leg 0) v.a, w12 (fun t x => t • x) (ESU.leg 0) v.F, 0)

variable [Request] [Design] [Moment]

/-- First taper in incoming history. -/
def veil (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - time (-8)) / r2)

/-- Leading strip defect. -/
def flare (ℓ : ESU → Phase) (p : ESU) : Res :=
  deriv veil p.1 • instant (ℓ p)

/-- Cut for the incoming defects, one through `time (-1)`. -/
def gate (t : ℝ) : ℝ :=
  Real.smoothTransition ((time 0 - t) / r2)

def head [StagePt] (f : ESU → Phase) (p : ESU) : Res :=
  gate p.1 • (residual f p - residual pump p)

/-- Incoming defects, folded onto the time circle. -/
def headError [StagePt] (f : ESU → Phase) (p : ESU) : Res :=
  head f (foldTime p.1, p.2)

theorem veil_zero {t : ℝ} (ht : t ≤ time (-8)) : veil t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) r2_pos.le)

theorem veil_one {t : ℝ} (ht : time (-7) ≤ t) : veil t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ r2_pos]
  unfold time at *
  linarith only [ht]

theorem gate_zero {t : ℝ} (ht : time 0 ≤ t) : gate t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) r2_pos.le)

theorem gate_one {t : ℝ} (ht : t ≤ time (-1)) : gate t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ r2_pos]
  unfold time at *
  linarith only [ht]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
