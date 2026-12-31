module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacAngel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ

/-!
# Transient calibration interface

In the long reversal, to scatter a source parcel on a pane, one picks a
**transient** correction, itself localized in time. The new source then
has sharp kick estimates in terms of testing the old source against
Jacobi probes.

See ADS, xray, and
ysoft. Here we formulate such a result as `TangentAPI`. The
transient is an internal function of the parcel, useful e.g. so we can
superimpose over days.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Micro Years Wave.WStable Action
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design] [Scene]

/-- Conditions on a localized source parcel `f` with conormal leading part `f₀`. -/
structure Parcel (i : HPane) (ε : Hy ℝ) (f f₀ : Hy Wave) : Prop where
  loc : Ev (|foldTime (mark i)| ≤ M ^ (-1.0013 : ℝ))
  size : Ev (m * M ≤ ε ∧ ε ≤ m * M ^ (-2 : ℝ))
  score : Score 0.1 f
  near : Near f i
  score₀ : Score 0.1 f₀
  near₀ : Near f₀ i
  bound₀ : OBall coarse (full 10) f₀ 1
  price₀ : OBall puff (full 0.01) f₀ (ε / Real.sqrt M)
  zero₀ : Ev (coneCut 0 f₀ = 0)
  move₀ (j : Fin 3) : OBall puff (full 0.01) (momOp (Leak.Z (.boost j)) f₀) (ε / Real.sqrt M)
  approx : OBall puff (full 0.01) (f - f₀) ε

variable [Kit] [Angel]

/-- Conditions on the transient `s` and the source after correction. -/
structure Glider (i : HPane) (ε : Hy ℝ) (f s : Hy Wave) : Prop where
  score : Score 0.3 s
  near : Near s i
  modest : OBall mist 1 s m
  pulse : Ev (wnorm 1 (oddPart (f - opPi s)) ≤
    8 * ‖oddTune (valve (prize f))‖ + mid ^ (-0.0001 : ℝ) * ε)
  gain : Ev (‖net (oddPart (f - opPi s)) - oddTune (valve (prize f))‖ ≤
    mid ^ (-0.0001 : ℝ) * ε)

class TangentAPI : Prop where
  parcel : ∃ s : [UIdx] → Pane → Wave → Wave → Wave,
    ∀ {i : HPane} {ε : Hy ℝ} {f f₀ : Hy Wave}, Parcel i ε f f₀ → Glider i ε f (s i f f₀)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
