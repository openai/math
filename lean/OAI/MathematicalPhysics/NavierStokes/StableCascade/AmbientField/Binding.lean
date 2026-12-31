module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.LiftingToModelOperators
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Passport
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate

/-!
# Trial atmosphere — license

The solver takes velocity in clipped environments, including
càdlàg histories measured in a spatial Gevrey norm. For calibration
we use smooth representatives before clipping and keep terms
matching the trial book itself (not just its prices).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open ReturnCalibration Repinning PressureFeedback Cage
open Main (Downbeat)

section
variable [Downbeat]

/-- Environment can literally play this print: through one
wind then the other (along with scalar setting `v`, no speed change). -/
structure Holds (w : Print) (u : WEnv.X) (v : ℝ) : Prop where
  view : ∃ e, Represents e u ∧ (Ev i,
    (e i).2 = (v, 0) ∧
    (∀ t ∈ Ico 0.18 (Downbeat.stop i), ⇑((e i).1.1 t) = w.per i t) ∧
    (∀ t ∈ Ico (Downbeat.stop i) (PhysicalCascade.lastTime i), ⇑((e i).1.2 t) = w.per i t))

variable [Cloud] [Coupon] [TrajectoryColumnBounds] [Repinning.Base] [StageMaps] [Activation.Nominal]

namespace TrajectoryColumnBounds

open Coupon Activation

/-- Execution of the trial book by the atmosphere ops,
including columns. And prices for output and push, in particular
relative to nominal in the sense required to activate Main. -/
class Binding : Prop where
  book {x} : Stamp x → Holds (trial x) (env x) 1
  turn {x} (c) : Stamp x → Holds (turn c) (envDot x c) 0
  low {x} (c) : Stamp x → (envDot x c).1.1 = 0
  cost {x} (c) : Stamp x → ‖envDot x c‖ ≤ tier 858.5
  climate {x} : Stamp x → Activation.Climate .trial (env x)
  clear : Activation.Climate .ideal (env ideal)

/-! The clock test uses a derivative in the velocity space itself,
not just pointwise in space. -/

open StableCascade Slot Vent Basin

variable [Vent]

def dialValue (x : Pack) (t : 𝓡) : high.Vel :=
  reg .wide high (x.H t) + pole (1, center t) (shadow x (psi t))

def dialRate (x : Pack) (t : 𝓡) : high.Vel :=
  reg .wide high (deriv x.H t) +
  pole (1, center t) ((Nscl ^ 2) • deriv (shadow x) (psi t)) +
  move (1, center t) (shadow x (psi t)) (0, -boost)

structure Swing (x : Pack) (f : ∀ i, ℝ → high.Raw i) : Prop where
  smooth : Ev i, ContDiff ℝ 1 (f i)
  pages : Ev i, ∀ t, ⇑(f i t) = (trial x).per i t
  val {T t} : Represents T t → t ∈ Icc 1 last →
    Represents (fun i => f i (T i)) (dialValue x t)
  rate {T t} : Represents T t → t ∈ Icc 1 last →
    Represents (fun i => deriv (f i) (T i)) (dialRate x t)

/-- In cavity time we need more than agreement after
periodizing the velocity formula. The values *and derivatives*
are realized from that formula through the literal print. -/
class Ticking : Prop where
  runs {x} : Stamp x → ∃ f, Swing x f

end TrajectoryColumnBounds
end

/-! We also keep the exact spout form of the periodic witness even
before singular observation. Narrow term switches off at the indicated
horizon even for real movies, and the pole term starts late. -/

open Basin Louver
open FrameRegistration (HighJet)
variable [Louver] [Downbeat]

namespace TrajectoryColumnBounds

def ByLines (i : ℕ) (w : ℝ → Raw.Field) : Prop :=
  ∃ g : ℝ → HighJet × HighJet × HighJet, ContDiff ℝ ∞ g ∧
    (∀ t, Downbeat.stop i ≤ t → w t =
      ⇑((spout i).reg .narrow high (g t).1 + (spout i).reg .wide high (g t).2.1 +
         (spout i).pole (1, FrameRegistration.Raw.center i t) (g t).2.2)) ∧
    (∀ t, 0.30 + 0.2 * (scalePower (p.S 210) i)⁻¹ ≤ t → (g t).1 = 0) ∧
    (∀ t, t ≤ 1 → (g t).2.2 = 0)

class Taper [Coupon] [TrajectoryColumnBounds] : Prop where
  exact_lines {x} : Stamp x → (Ev i, ByLines i ((trial x).per i))

end TrajectoryColumnBounds

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
