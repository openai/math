module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Alloy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot

/-!
# Critical realizations for horizontal pin tails
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Scale _root_.Filter Horizontal
open Y hiding badge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable (r : A.Rink R χ) {I : Batch}

/-- Jet-launch data. Perspective of horizontal defect assembly:
a needle for every axis, Gaussian-rational marker, and batch of scalar inputs.
It must fit for active axis, marker of unit weight. Its pivot must be
realized by the Y move in this rink (in tableau representatives),
scaled by exactly Flash. Tails linear; singleton support when inserting a
single shot. Independently of the construction of these data, we will
deduce a lower bound on tails using the finite Y law. -/
structure Goalie (s : A.Shines R) (a : A.Alloy) (q : QBatch I) (S : Finset (Place ℚ)) where
  pin : Pins r I S
  fits {x p} (hx : r.active x) (hp : OnPitch χ p) (l) :
    (pin x p l).Fits
  critical : CriticalRead s q r pin
  fund (x : ℕ) (p : d → GaussRat) (h : HB I) :
    r.lamp.Slides I →ₗ[A.Z.R] ((A.dust I).X.slot ∅ (-badge S x h)).H 1
  fund_tail (x p h l) : fund x p h l = (pin x p l).tail h
  dot {x p} (hx : r.active x) (hp : OnPitch χ p) {h} (hh : 1 ≤ h) (l) :
    fund x p h (r.lamp.insert I l) ∈ (a.sky I).spin.dot _ _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
