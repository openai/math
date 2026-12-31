module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.DiagnosticRightInverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Definition
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Payload

/-!
# Trial atmosphere

For a chamber trajectory there are two versions:

* trial: actual imposed velocity to be used on trial (i.e.,
  in the model; not the physical velocity);
* nominal: the one used as reference when pricing discrepancies
  (also used for geometry and late equations).

Likewise for a column. The nominal version uses additional
suppression, important for exact core agreement with the effective
field, tiny even on sharp time windows.

`TrajectoryColumnBounds` supplies the two versions — in the trajectory case one
nominal, on the central trial. We keep particular representatives
and agreement through layer handoff for trials. See `Binding`
for how they bind to the atmosphere and activation stages;
`Window` for core receipts for the cage.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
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

open ReturnCalibration Repinning
open PressureFeedback Cage RankOneShear
open Guard (dSpan)
open Main (Downbeat)

/-- A Col velocity (bounded support, not literal compactness) paired with a raw movie (periodic). -/
structure Print where
  wind : Field3
  per : RepresentativeSequence (ℝ → R3 → R3)

instance : Sub Print :=
  ⟨fun a b => ⟨a.wind - b.wind, a.per - b.per⟩⟩

abbrev untilTime (i : ℕ) := 0.30 - 0.5 * (PhysicalCascade.cash 208 i)⁻¹

abbrev printWidth := tier 23

namespace Print

structure Roll (i : ℕ) (w : ℝ → R3 → R3) (fee : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry w)
  per (t) : IsPer (P i) (w t)
  sol (t) : coordDivergence (w t) = 0
  price (k) {t} : t ∈ PhysicalCascade.wakes i →
    JetBoundOn k 2 (PhysicalCascade.big 23 i)⁻¹ (w t) univ fee

/-- The bill at one exponent: for spatial jets and time arcs alike. -/
structure Bill (w : Print) (d : Ports.Dial) (cost : ℝ) : Prop where
  reg : Regular (Function.uncurry w.wind)
  home : Home univ (Real.exp (p.S 218.4)) w.wind
  sol (t) : cdiv univ (w.wind t) = 0
  spatial {t} : t ∈ Guard.dSpan → ∀ x,
    JetBound {v | ‖v‖ ≤ printWidth⁻¹} (w.wind t) x (Real.exp cost)
  priced (s : Strip) : s.center ∈ Guard.dSpan → s.width ∈ d.width s.center → s.I ⊆ Guard.dSpan →
    Priced s w.wind (Real.exp cost)
  roll : Ev i, Roll i (w.per i) (scalePower cost i)
  mixed (k) : ∃ d : ℝ, Ev i, ∀ t ∈ PhysicalCascade.wakes i, ∀ x,
    JetBoundAt k 1 1 (Function.uncurry (w.per i)) (t, x) (scalePower d i)
  follows {T t Y y} : Represents T t → VRep Y y → ‖y‖ < Real.exp (p.S 218) →
    VRep (fun i => w.per i (T i) (Y i)) (w.wind t y)

abbrev Seal (w : Print) (d : Ports.Dial) :=
  w.Bill d (p.B 299.5)

abbrev Tilt (w : Print) (d : Ports.Dial) :=
  w.Bill d (p.B 858.5)

abbrev Tiny (w : Print) (d : Ports.Dial) :=
  w.Bill d (-p.B 1002)

abbrev Reduction (w : Print) (d : Ports.Dial) :=
  w.Bill d (p.B 1000 * -p.S 971.04)

end Print

/-- The nominal print (undotted). -/
abbrev home [Cloud] : Print := ⟨Cloud.H, Cloud.sky⟩

open Coupon

/-- Other prints: trajectory (`trial`), column (`turn`), nominal
column (`panel`). See `Text` for their atmosphere scores. -/
class TrajectoryColumnBounds [Coupon] where
  trial : Pack → Print
  turn : Code → Print
  panel : Code → Print

variable [Cloud] [Coupon] [TrajectoryColumnBounds]

/-- Low cost through an initial segment extending beyond the layer.
The pulse itself goes unchanged through the layer handoff. -/
class Sunroof [Downbeat] : Prop where
  handoff : Ev i, ∀ t ≤ Downbeat.stop i,
    Cloud.sky i t = periodize (P i) ((Downbeat.seed i).V t)
  mild : Ev i, ∀ t ≤ untilTime i, ∀ x k,
    JetBoundAt k 2 (PhysicalCascade.cash 209.8 i)⁻¹ (Function.uncurry (Cloud.sky i))
      (t, x) (PhysicalCascade.cash 209.8 i)

namespace TrajectoryColumnBounds

/-- What we pay — including jointly for pairs (by taking
the *literal* raw difference as representative).
And even exact raw agreement early in the chamber. -/
class Prices : Prop where
  basis : home.Seal dial
  arm {x} : Stamp x → (trial x).Seal dial
  drop {x} : Stamp x → (trial x - home).Reduction dial
  sharp : (trial ideal - home).Tiny dial
  tangent (c) : (turn c).Tilt dial
  sleeve (c) : (panel c).Tilt dial
  saving (c) : (turn c - panel c).Tiny dial
  match_arm {x} : Stamp x → (Ev i, ∀ t ≤ untilTime i,
    (trial x).per i t = Cloud.sky i t)
  dawn (c) : Ev i, ∀ t ≤ untilTime i, (turn c).per i t = 0

def clearance (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  1 ≤ t → ‖Slot.rStar‖ / Real.exp (p.S 1170) < ‖x - Slot.center t‖

/-- Unit-panel receipt; kept separate so a user needn't import
the full calibration construction. -/
class Plane : Prop where
  sight (c) {t x} : t ∈ Guard.dSpan → ‖x‖ ≤ 1 → clearance t x →
    (panel c).wind t x = Ports.incident (bid c).effective (bid c).j t x

/-- Payload discrepancy up to a tiny suppressible history. -/
def Tint (u v : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  JetBound (Metric.closedBall 0 (Real.exp (p.S 217))⁻¹)
    (u - v) x (Real.exp (p.B 1006))⁻¹

/-- Readable through the aperture: payload residuals;
even exact agreement for the panel's effective field. -/
structure Glazed [Repinning.Base] (t : 𝓡) (x : AsymptoticVector3) : Prop where
  clearance : clearance t x
  base : Tint (Ports.incident ideal.H ideal.J t) (Cloud.H t) x
  column (c) : Tint (Ports.incident (bid c).h (bid c).j t) ((panel c).wind t) x
  copy (c) : (panel c).wind t x = (bid c).incident t x
  base_agree : ‖x‖ ≤ 1 → Cloud.H t x = ideal.ambient t x

end TrajectoryColumnBounds

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
