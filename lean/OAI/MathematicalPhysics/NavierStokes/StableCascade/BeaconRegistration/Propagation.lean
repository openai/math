module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Basic
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus

/-!
# Propagating through the aperture

Harmonic continuation problem in Paper IV CF.

We have a regular-plus-exterior jet. Its velocity signal is weakly small on
moving samples near the side. We know the regular coefficients bounded
on a somewhat larger radius, the exterior on a somewhat smaller radius.

Continue both to full side radius, losing a bit in precision.

There are only fixed degrees here. But the loss from reading an aperture is
exponential in the recovered degree; it's important we don't lose this for
the *port* degree, which is far too large. A
pair of keys determines the scales of the calculations:

* Taylor to very high degree near the sample center;
* recovering only much lower degree — enough to recover the entire signal
  given how cheap the **tails** are already at side radius, and costing only
  a small part of the accuracy exponent.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.BeaconRegistration

open Analysis.AsymptoticField VJet
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

abbrev Note (d) := Col (VJet d)
abbrev Chord (d e) := Note d × Note e

/-- Velocity on a chamber-radius shell, of both contributions, when both
normalized to that radius. The applications use the side radius. -/
def play {d e} (j : Chord d e) (x : AsymptoticVector3) :=
  ceval j.1 x + couter j.2 x

/-- Rescale the two normalizations (no velocity factor). -/
def scalePair {d e} (p q : 𝓡) : Chord d e →L[𝓡] Chord d e :=
  (cscale p).prodMap (cscaleOut q)

variable [Params]

open HarmonicTransfer SensingAperture RotatingShear

/-- Second (inner) calibration shell. -/
abbrev innerRing := ns (Ex.ap - 2 * Ex.side)

/-- Shrink a wide pair (normalized at `Rc`, `innerRing`) to side radius.
Again no velocity factor. -/
abbrev shrink {d e} : Chord d e →L[𝓡] Chord d e :=
  scalePair (TwoRegionControl.rSide / Rc) (TwoRegionControl.rSide / innerRing)

abbrev stripWidth := cpowN (-2 * wp)

structure Grid where
  R : 𝓡 → AsymptoticMatrix3
  jitter : AsymptoticVector3 → 𝓡 → AsymptoticVector3

abbrev plane := {x : AsymptoticVector3 | ‖x‖ ≤ 1 ∧ x 1 = 0}

def Grid.z (g : Grid) (x : AsymptoticVector3) (t : 𝓡) :=
  asymptoticUnitVec 2 + stripWidth • (g.R t *ᵥ (x + g.jitter x t))

variable [FarApart]

structure Scan (s : Stops) (i : Bool) (g : Grid) {d e}
    (h : 𝓡 → Chord d e) : Prop where
  ni : NearlyInternalOn h (win s i).span
  bound : ∀ t ∈ (win s i).span, ‖h t‖ ≤ Real.exp (0.001 * gain i)
  ortho : ∀ t, g.R t * (g.R t)ᵀ = 1
  turn : Band (win s i) g.R 1
  jitter : ∀ x ∈ plane, Band (win s i) (g.jitter x) (Real.exp (-a.ω))
  read : ∀ x ∈ plane,
    Weak (win s i) (fun t => play (shrink (h t)) (g.z x t)) (Real.exp (-0.988 * gain i))

class Propagation : Prop where
  continueWeak {s : Stops} {i : Bool} {g : Grid} {d e} {h : 𝓡 → Chord d e} :
    Scan s i g h → Weak (win s i) (fun t => shrink (h t)) (Real.exp (-0.977 * gain i))

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
