module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Reservoir

/-!
# Ward propagation for a monochromatic encounter

Reflecting proof (ADS G-end). On a tiny disc at the wall we are given
conditions in Yang-Mills variables: background field, two waves (one per
leg), some quadratic responses. We want the Einstein equations for each
wave and for the soft (conjugate-interaction) response.

This is a Cauchy and separation problem in a through-analytic patch.
The waves oscillate but their envelopes are slow, and there is
a transverse phase gap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Cache Reed
open Drums (Kit)
open scoped Matrix
open scoped FastInstances

variable [Zoom]

/-- One encounter on a disc at the wall. -/
structure Note where
  o : KV 4
  r : ℝ
  kit : Drums.Kit
  key : KV 4 → Potential KC
  phase : Bool → KV 4 → K
  leg : Bool → ZConn
  mixed : ZConn
  soft : Conn

namespace Note

variable (n : Note)

def patch : Set (KV 4) := disc n.r n.o

def gap (x : KV 4) : K := n.phase true x - n.phase false x

section

variable {B Z : Type} [AddCommGroup B] [SMul K B] [Prices B]
  [Tint Z B] [Hue B Z] [AddCommGroup Z]
  (f : Instrument B)

/-- Single-wave coefficient. -/
def signal (σ : Bool) (x : Space) : Z :=
  z₁ f n.kit x (n.leg σ)

/-- Mixed coefficient. -/
def beat (x : Space) : Z :=
  z₁ f n.kit x n.mixed +
    z₂ f n.kit x (n.leg true) (Tint.bar (n.leg false))

/-- Soft coefficient. -/
def response (x : Space) : B :=
  d₁ f n.kit x n.soft + ∑ σ, wick f n.kit x (n.leg σ)

end

def dleg (σ) := n.signal Kit.g σ
def dsoft := n.response Kit.g

structure Wave (x : Space) : Prop where
  base : n.kit.wave x = 0
  leg (σ) : n.signal Kit.wave σ x = 0
  mixed : n.beat Kit.wave x = 0
  soft : n.response Kit.wave x = 0

structure Collapse (x : KV 4) : Prop where
  hol : HolAt n.key x
  leg : traceZ (n.leg true) x + traceZ (n.leg false) x =
    (0, tint (fun f => n.kit.d.initial 0 f x) n.key)
  soft : traceZ n.soft x + (2 : K) • Tint.re (traceZ n.mixed x) = 0

/-- Slow fields on this disc. -/
structure Even {A : Type} [Prices A] [Arcs A] (f : Space → A) : Prop where
  hol : Hol f n.patch
  price : ∃ p, ∀ x ∈ n.patch, Price p (f x)

/-- Evenness of the envelopes of variations.

For separation we need slow fields on the whole disc. This
hypothesis includes the consequence of the reservoir formulas
for the encounters used here; in fact we only need this on tone.
-/
structure Envelopes (f : Drums.Scalar) : Prop where
  leg (σ) : n.Even (fun x => demod (n.phase σ x) (n.signal f σ x))
  mixed : n.Even (fun x => demod (n.gap x) (n.beat f x))
  soft : n.Even (n.response f)

structure Ready : Prop where
  wall : z n.o = 0
  rate : 0 ≤ n.r
  live (x) : x ∈ n.patch → Live n.kit x
  wallAt : ∃ τ, ∀ x ∈ n.patch, z x = 0 → n.kit.WallAt τ x
  tone (x) : x ∈ n.patch → n.kit.tone x = 0
  leg (σ x) : x ∈ n.patch → ChordAt (n.leg σ) x
  mixed (x) : x ∈ n.patch → ChordAt n.mixed x
  soft (x) : x ∈ n.patch → NoteAt n.soft x
  slow {f} : Reservoir f → n.Envelopes f
  gap : Hol n.gap n.patch
  separated : ∃ J, n.r < J ∧
    ∀ x ∈ n.patch, ExactPrice (-J) (difZ n.gap x (-dr x))
  equations (x) : x ∈ n.patch → n.Wave x
  collapse (x) : x ∈ n.patch → z x = 0 → n.Collapse x

/-- Linearized Einstein for each leg, and Einstein with the quadratic
conjugate source for the soft metric. -/
structure Einstein (x : KV 4) : Prop where
  leg (σ) : tint (fun v => WAction.dB omega n.kit.g v x) (n.dleg σ) = 0
  soft :
    let h v := WAction.d2B omega n.kit.g v v x
    WAction.dB omega n.kit.g n.dsoft x +
      ∑ σ : Bool, (h (Tint.re (n.dleg σ)) + h (Tint.im (n.dleg σ))) = 0

end Note

class WardTheory : Prop where
  propagate [Zoom] (n : Note) : n.Ready → ∀ x ∈ n.patch, n.Einstein x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
