module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.Analysis.Calculus.JetBounds.Definition
import OAI.Analysis.AsymptoticField.Scalar
import Mathlib.Topology.MetricSpace.Ultra.Pi


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Main

open Set Analysis.AsymptoticField HarmonicTransfer Program
open scoped FastCol

structure SeedWave where
  /-- Ambient compact velocity (periodize for chamber use). -/
  V : ℝ → R3 → R3
  /-- Wave coefficients at unit radius, before passage to Col. -/
  P : ℝ → VJet 2

/-- Real estimates. -/
structure SeedWave.Nice (w : SeedWave) (r R C a b : ℝ) : Prop where
  jet (k z) : JetBoundAt k 2 C⁻¹ (Function.uncurry w.V) z C
  pjet (k t) : JetBoundAt k 2 C⁻¹ w.P t C
  div (t) : coordDivergence (w.V t) = 0
  core (t) {x} : ‖x‖ < r → w.V t x = (w.P t).eval x
  supp (t) {x} : R < ‖x‖ → w.V t x = 0
  quiet {t} : t ∉ Ioo a b → w.V t = 0 ∧ w.P t = 0

/-- Every representative time gives the indicated sharp coefficients. -/
def Emits [Scale] (w : RepresentativeSequence SeedWave) (u : Wave 2) : Prop :=
  RepOn (fun i => (w i).P) u univ

variable [Scale]

/-- Main chamber pulse over [0.130, handoff]. -/
class Downbeat where
  seed : RepresentativeSequence SeedWave
  stop : RepresentativeSequence ℝ
  brief : Wave 2
  /-- Stop time in sharp coordinates. -/
  mark : 𝓡

namespace Downbeat

variable [p : Params] [Downbeat]

class Ready : Prop where
  times : Ev i, stop i ∈ Icc 0.18 0.30
  end_represents : Represents stop mark
  nice : Ev i, (seed i).Nice
    (scalePower (p.S 219.5) i) (scalePower (p.S 218.5) i) (scalePower (p.S 211.6) i) 0.130 (stop i)
  emits : Emits seed brief
  active : TwoRegionControl.Active 0.130 mark brief (TwoRegionControl.e 212)

end Downbeat

end StableCascade.Main

/-!
## The guard band

For particular pulses we ask for a tame motion on just
the sharp annulus at radius `bandRadius`. Used during
early operation of Main, on slot time. The motion stays
on that band, controls change in radius, and follows
the pulse exactly.

A specification on the sharp pulse itself — does not ask for
an exact closed motion for each real component.
-/

namespace StableCascade.Guard

open Program Analysis.AsymptoticField Set Metric
open scoped FastCol

variable [Scale] [ps : Params]

abbrev bandRadius := ns (ps.S 232)
abbrev bandSize := scalePowerNorm (ps.S 232)

/-- The guard band; exact sharp radius. -/
def band : Set AsymptoticVector3 := {x | ‖x‖ = bandSize}

abbrev bandRate := TwoRegionControl.e 210.8

structure BandMap (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  maps (t) : MapsTo (f t) band band
  reg : RegularOn (Function.uncurry f) (univ ×ˢ band)
  jet (t) {x} : x ∈ band →
    JetBound (closedBall 0 bandRate⁻¹) (Function.uncurry f) (t, x) bandRate

/-- Sharp motion, with its inverse, before imposing closure. -/
structure VestPair (a : 𝓡) (u : Wave 2) (f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  good : BandMap f
  back : BandMap g
  inverse (t) : InvOn (g t) (f t) band band
  ode (t) {x} : x ∈ band →
    HasDerivAt (fun s => f s x) (VJet.ceval (u t) (f t x)) t
  radial (t) {x} : x ∈ band → ‖clen (f t x) - clen x‖ ≤ 1
  before {t} : t ≤ a → EqOn (f t) id band

/-- There is a sharp annulus motion that returns. -/
def Vest (a b : 𝓡) (u : Wave 2) : Prop :=
  ∃ f g, VestPair a u f g ∧ ∀ ⦃t⦄, b ≤ t → EqOn (f t) id band

/-- ... not asking that the motion return. -/
def VestLeft (a : 𝓡) (u : Wave 2) : Prop :=
  ∃ f g, VestPair a u f g

theorem band_open : IsOpen band := by
  simpa [Metric.sphere, band] using
    IsUltrametricDist.isOpen_sphere (0 : AsymptoticVector3)
      (show bandSize ≠ 0 from Real.exp_ne_zero _)

theorem norm_bandRadius : ‖bandRadius‖ = bandSize := norm_cpowN _

end StableCascade.Guard

end

end OAI.MathematicalPhysics.NavierStokes
