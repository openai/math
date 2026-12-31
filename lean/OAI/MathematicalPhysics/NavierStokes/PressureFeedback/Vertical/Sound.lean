module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.CertificateAndEstimatesOfRR

/-!
# Seams for rough testing

The result of this argument is described in Sail (`RRTheory`).
Here are two intermediate estimates.

* `Sound`: stability at each fixed point in the sleeve, simultaneously
  in time and angles. The core of vertical inversion is local in
  that sense.
* `Sieve`: after testing fields in label-space against vertically
  oscillating packets. From the fixed-point estimates, testing can
  afford div-curl errors; the packets suffice for reconstruction or
  reduction to the low read.

See Ballast for the fixed-point stability proof, Test to pass to
testing, Shannon for reconstruction. See Wire for assembly (two
watches, laws, high modes).

## Frozen tests

Paper III RR. For use in testing vertical packets in a sleeve.

At each fixed x in the workspace, use all the angle derivatives,
and a vertical derivative at frequency ξ. Even allowing errors in
these div-curl formulas we control the velocity and gradient by
the defect. We don't require any joint regularity in x. We allow
errors not just bounded in units of ξ but also at each (possibly much
faster) wavelength if oscillatory in that angle.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Vertical

open Relay PressureFeedback AsymptoticField Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Sound

/-- Single complex mode in the probe angle. -/
def mode (m : 𝓡) (v : Ang → C3) : Prop :=
  ∀ θ z, v (θ + Pi.single probe z) = cchar 1 m z • v θ

/-- Read at probe angle zero. -/
def fix (θ : Ang) : Ang := Function.update θ probe 0

abbrev Sheet := 𝓡 → Ang → C3
abbrev Discount := 𝓡 → 𝓡 → 𝓡

variable [param : Params] (e : Ship) (g : Deck) (x : AsymptoticVector3) (m : 𝓡)

/-- Angular symbol with through-time values. -/
structure Signal (a : Sheet) : Prop where
  ni : NearlyInternalOn (Function.uncurry a) (g.span ×ˢ univ)
  reg : ∀ t ∈ g.span, Regular (a t)
  jet : ∃ C, ∀ t ∈ g.span, ∀ θ, JetBound {d | (0, 0, d) ∈ Deck.cap 0 0} (a t) θ C
  periodic (i) : ∀ t ∈ g.span, ∀ θ, a t (θ + Pi.single i 1) = a t θ
  mode : ∀ t ∈ g.span, Sound.mode m (a t)
  quiet : x ∉ g.lanes → ∀ t ∈ g.span, ∀ θ η, a t θ = a t η

/-- Defect after freezing in space *and* setting probe angle to
zero in the coefficients (only). Here q plays the gradient.
δ a discount kernel on the time primitive. -/
def error (δ : Discount) (a q : Sheet) (t : 𝓡) (θ : Ang) : C3 :=
  let P := g.F (t, x, fix θ)
  cMat (Pᵀ * P) *ᵥ a t θ + q t θ +
    cMat (g.B (t, x, fix θ)) *ᵥ intervalIntegral g.start t (fun s => δ t s • a s θ)

/-- Weighted size. -/
def Soft (w : 𝓡 → ℝ) (a : Sheet) (d : ℝ) : Prop :=
  ∀ t ∈ g.span, ∀ θ, ‖a t θ‖ ≤ d * w t

/-- Small divergence or curl error at fixed time. Decompose as
a sum of fast-angle oscillations of amplitude d / wavelength each,
plus a remainder of amplitude d × h. -/
def Mist (h d : ℝ) (f : Ang → 𝓒) : Prop :=
  ∃ u : Index → Ang → 𝓒, (∀ i, NearlyInternal (u i) ∧
    (∀ θ : Ang, intervalIntegral 0 1 (fun z => u i (θ + Pi.single i z)) = 0) ∧
    (∀ θ, ‖u i θ‖ ≤ d / ‖FinalInsertion.Master.pitch i‖)) ∧
    (∀ θ, ‖f θ - ∑ i, u i θ‖ ≤ h * d)

/-- Derivative including all angles (including probe) and vertical twist. -/
def D (ξ : 𝓡) (j : Fin 3) (a : Ang → C3) (θ : Ang) : C3 :=
  (cI * ((ξ * asymptoticUnitVec 2 j : 𝓡) : 𝓒)) • a θ +
    ∑ i, e.reed.grad i x j • dirDerivWithin univ (Pi.single i 1) a θ

/-- A priori estimate at fixed mode. When the frequency
floor `hmin` is positive allow even ξ = 0. -/
def Stable (δ : Discount) (w : 𝓡 → ℝ) (hmin : ℝ) : Prop :=
  ∀ ξ : 𝓡, 0 < max hmin ‖ξ‖ →
    ∀ {a q}, Signal g x m a → Signal g x m q →
    ∀ d, 0 ≤ d → Soft g w (error g x δ a q) d →
    (∀ t ∈ g.span,
      let thin := Mist (max hmin ‖ξ‖) (d * w t)
      thin (fun θ => ∑ j, D e x ξ j (a t) θ j) ∧
      ∀ i j, thin (fun θ => D e x ξ i (q t) θ j - D e x ξ j (q t) θ i)) →
    Soft g w a (ShearAmplifier.cap 811.93 * d) ∧ Soft g w q (ShearAmplifier.cap 811.93 * d)

/-- At any standard mode (in ℤ). For the mean this allows
arbitrary monotone weights. -/
structure Standard : Prop where
  mean (w) : (∀ t ∈ g.span, 0 < w t) → MonotoneOn w g.span →
    Stable e g x 0 (fun _ _ => 1) w 0
  osc (m : ℤ) : Stable e g x m (fun _ _ => 1) (fun t => exp (e.rise t x)) 0

/-- Also at a high mode (hyperinteger), with discount
instead of weight. -/
def Large : Prop :=
  ∀ m ∈ cInt, 2 ≤ |m| → |m| ≤ ShearAmplifier.sp 1.28 →
    Stable e g x m (discount |m| (e.focus (x 2))) (fun _ => 1) (ShearAmplifier.cap 812)

end Sound

/-!
## Tested packet theorem

Seam in the proof towards `RRTheory`: solutions can be tested against
any vertical packet windows, frequency ξ, bandwidth L. Bounds through
the span, on the original leaf, in space and angles. In the two versions:

* candidates (pressure tests) need only be estimated at high vertical
  frequencies ξ; off core they have no such frequencies at all.
* single modes can be estimated at *any* vertical frequency.

So outside this theorem it remains to perform signal processing: for
candidates, reduce to vertically cheap candidates by eliminating
expensive frequencies one knows are tiny; for single modes, just
reconstruct.
-/

namespace Sieve

/-- Allowed test windows on the unit box. -/
structure Window (φ : 𝓡 → 𝓒) : Prop where
  reg : RegularOn φ (Ioo (-2) 2)
  jet : ∀ s ∈ Ioo (-2) 2, JetBound {v | ‖v‖ ≤ 1} φ s 1
  supp : ∀ s ∈ Ioo (-2) 2, 1 / 2 < |s| → φ s = 0

/-- Real-part testing by a packet of vertical frequency ξ,
centered at input point p. -/
def test (ξ L : 𝓡) (φ : 𝓡 → 𝓒) (a : Pt → AsymptoticVector3) (p : Pt) : AsymptoticVector3 :=
  intervalIntegral (-1) 1 fun s =>
    cre (AsymptoticField.wave (-ξ * (s / L)) * φ s) • a (p + (0, (s / L) • asymptoticUnitVec 2, 0))

variable [param : Params]

/-- Bandwidth fits above geometry and below signal size (or floor). -/
def Fits (floor : ℝ) (ξ L : 𝓡) : Prop :=
  ShearAmplifier.cap 811.992 ≤ ‖L‖ ∧ ShearAmplifier.cap 811.94 * ‖L‖ ≤ max floor ‖ξ‖

/-- High-frequency test estimates in probe-weighted costs
(and exact silence away from core). -/
def Tail (g : Deck) (d : ℝ) (a : Pt → AsymptoticVector3) : Prop :=
  ∀ {ξ L}, Fits 0 ξ L → ∀ {φ}, Window φ →
    g.Costs (test ξ L φ a) (ShearAmplifier.cap 855 * d) ∧
    ∀ p ∈ g.here, p.2.1 ∉ g.core → test ξ L φ a p = 0

/-- All-frequency test estimates (uniform). -/
def Slices (g : Deck) (d : ℝ) (a : Pt → AsymptoticVector3) : Prop :=
  ∀ {ξ L}, Fits (ShearAmplifier.cap 812) ξ L → ∀ {φ}, Window φ →
    g.Small (ShearAmplifier.cap 855 * d) (test ξ L φ a)

/-- Test a discounted single mode against all frequencies. -/
def Tested (g : Deck) (focus : AsymptoticVector3 → 𝓡) : Prop :=
  ∀ m ∈ cInt, 2 ≤ m → m ≤ ShearAmplifier.sp 1.28 →
    ∀ h, vert ≤ h → ∀ a q, g.Mono h m a q →
    ∀ d, 0 ≤ d → g.Small d (g.monoDefect focus m a q) →
      Slices g d a ∧ Slices g d q

/-- Price of expensive vertical frequencies for pressure-law candidates. -/
def Tails (g : Deck) (b : ℝ) : Prop :=
  ∀ {c}, Vertically g c →
    ∀ h, vert ≤ h → ∀ {p l}, Candidate g b h p l →
      ∀ d, 0 ≤ d → g.Costs (l.defect g c.pulse) d → Tail g d l.a ∧ Tail g d (l.grad g)

end Sieve

end PressureFeedback.Vertical

end

end OAI.MathematicalPhysics.NavierStokes
