module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResidualAims
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Film
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ribbon.Basic
public import OAI.Analysis.IncompressibleFlow.Cubature.DiffusionStretching

/-!
# Slice receipts

Interface within Paper IV. Balancing across positive mesh slices before
invoking the immersed measurements.

* Each change in the displayed q must be billed on the whole test arena:
  the discrepancy with the Euler step from the velocity reading must
  be small.
* During an ink episode there must also be a passive test available, in
  a chamber where we can compare velocities on the footprint of the seal.
  We won't ask for passive accuracy outside that chamber.
* For both receipts, the defect test is at a single point. It needs the
  reading only through first derivatives there, plus local calibration to
  the knot's effective velocity (`Spot.fused`) on the fit region when
  charging at active ages.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set Calendar
open scoped FastVector ContDiff
open scoped Topology

variable [Scale] [p : Params] [Calendar]

open Ribbon

abbrev pigment := high 950.5
abbrev viscosity (i : ℕ) := (scalePower Expo.visc i ^ 2)⁻¹

variable [Almanac]

def Film.tint (f : Film) (i a j : ℕ) := (f a j).fused i a j (f.raw a j)

structure PulseTest (i a j : ℕ) (f : Film) (u : Flow) (x : R3) : Prop where
  pos : Positive i j
  rate : Armed i a j (f a j)
  point : ‖x‖ ≤ pigment i
  jet : JetBoundAt 1 1 1 u x (pigment i)
  sol : coordDivergence u x = 0
  image : a ≤ active → x ∈ fit i a j → u =ᶠ[𝓝 x] f.tint i a j

/-- Chamber parameters through an ink episode. -/
structure Reservoir where
  pose : ℝ → Ride
  κ : ℝ → ℝ
  v : ℝ → Flow

namespace Reservoir

variable (r : Reservoir) (i : ℕ) (f : Film)

/-- Response in slot coordinates at knots of an episode. -/
def response (g : ℝ → Flow) (j : ℕ) : Flow :=
  (r.pose (time i 0 j)).push (g (time i 0 j))

structure Full (start stop : ℕ) (band : ℝ → R3 → ℝ)
    (guards : Flow → Flow → Prop) : Prop where
  well : Well.Filled i (time i 0 start) (time i 0 stop) r.κ r.v guards
  pose : ∀ t ∈ Icc (time i 0 start) (time i 0 stop), (r.pose t).Bounds 10
  charged {d σ g j u x t} :
    t ≤ time i 0 j →
    Well.Travels i t (time i 0 stop) r.κ r.v d σ g →
    PulseTest i 0 j f u x → j ∈ Ico start stop →
    0.4 ≤ band (time i 0 j) x → x ∈ fit i 0 j →
    ‖Cubature.defect (viscosity i) (f 0 j).duration u
      (r.response i g j) (r.response i g (j + 1)) x‖ ≤
    (f 0 j).duration * chilly 0.008 i

end Reservoir

variable [Cinema] [Markers]

/-- Unit-time defect allowance for the displayed q. -/
abbrev Score.tier (i a : ℕ) : ℝ :=
  if a ≤ active then chilly 0.008 i else high 951 i

class PaidUp (i : ℕ) : Prop where
  billed {a j f u x} : Roll i a f → PulseTest i a j f u x →
    ‖Cubature.defect (viscosity i) (f a j).duration u (f a j).q (f a (j + 1)).q x‖ ≤
    (f a j).duration * Score.tier i a
  reservoir {f} : Roll i 0 f → ∀ c : Ink, ∃ r : Reservoir,
    (c ≠ .main → r.pose = fun _ => .refl) ∧
    r.Full i f (c.act.first i) (c.act.last i) (c.chamber.stamp i) (c.guards i)

class Invoiced : Prop where
  good : Ev i, PaidUp i

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
