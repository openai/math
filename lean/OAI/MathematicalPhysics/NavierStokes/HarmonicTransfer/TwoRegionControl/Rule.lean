module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.Analysis.AsymptoticField.UltrametricContinuousFunctions
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.Vector

/-!
# Command rules for analytic-disc matching

This is our version of "admissible command rule" and the associated
return geometry (Paper II, §24, `CW.o3`, `CW.r1`, and interface to
`def:A17.trial`).

* Think of a `Rule` as issuing the early command as a function of the
  observations: the background and the return. It is about **programs**.
  Admissibility says nothing about successful realization of the array
  transports, or even carrying out some main motion. There is a separate
  suppression condition `Suppresses`, for protecting the main program.
* Here we restrict to rules compatible with analytic discs,
  and use an actuated form. The rule **recodes** return data to actuators;
  its **response** is defined for the whole actuator box, independent
  of whether the guessed actuators are recoded from a valid return.
* The geometry is all in side and arrival units; `B` goes from arrival
  coordinates to side coordinates (i.e., *backwards* along the
  return, compare $\mathcal P$ in CW.o3). `Shore` specifies a graph near which
  this part of the return must originate, and a tangent contraction factor.
  Valid return data satisfy `Cove`. The command may react to the whole
  return function on this region (not restricted to a fixed finite jet).
* Thus a matching theorem with such rules is not a statement about
  *all* Lipschitz command rules from `CW.o3`. For example our Col
  transfer theorem does use a somewhat broader interface
  (`Operational`; in particular no need for disc compatibility of
  the response itself), but still uses actuators and disc
  compatibility of recoding.

## Two diagnostics

Paper II §24, especially CW.o3. Before knowing the whole program we can guess
the field felt by the packets in the side region and use this information to
synthesize the command there. We also need to guess data related to the future
motion, the return. Instead of prescribing a box for Taylor coefficients we
guess *small additions to local motors*. This lets us use information even
about the return function. The local motors are incompressible time-dependent
vector fields to be synthesized via harmonic pulses; they will
provide the magnification necessary for the tiny guessed data to make a
difference. The rule's dependence on both guesses should be Lipschitz and
preserve analytic discs in the Colombeau sense; as inputs to the matching
solver we do not need near-internal dependence.

Terms:
* `Breeze`: valid tiny background field for shear/plus, in side units.
* `Motor`: a maneuver to synthesize with pulses; one per window, in side
  or arrival units, **rescaled to unit time**.
* `Anchor`: actuator to align packets. Pair of tiny motor additions, for
  registration (beginning of minus) and placement (end of plus), in this
  order.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TwoRegionControl

open Program Set Metric Function Analysis.AsymptoticField
open scoped FastCol BoundedContinuousFunction Pointwise

section
variable [Scale] [p : Params]

abbrev Wind := 𝓡 → AsymptoticVector3 → AsymptoticVector3

/-- Bound for both types of guesses. -/
abbrev mist := Real.exp (-1e39)

abbrev swTime := Icc tTurn tBack
abbrev swBall : Set AsymptoticVector3 := ball 0 1

/-- Diagnostic of the background in the side region. Needn't be harmonic;
satisfies incompressibility. -/
structure Breeze (b : Wind) : Prop where
  ni : NearlyInternalOn (uncurry b) (swTime ×ˢ swBall)
  reg (t) (ht : t ∈ swTime) : RegularOn (b t) swBall
  jet (t) (ht : t ∈ swTime) (x) (hx : x ∈ swBall) :
    JetBound (closedBall 0 1) (b t) x mist
  div (t) (ht : t ∈ swTime) (x) (hx : x ∈ swBall) :
    cdiv univ (b t) x = 0

/-- A spatially localized, temporally localized incompressible velocity (normalized to
time interval `[0,1]`; amplitude budget `A`, jet-control radius `L⁻¹`). A synthesis target;
needn't itself be harmonic. -/
structure Motor (v : Wind) (L A : ℝ) : Prop where
  reg : Regular (uncurry v)
  jet (q) : JetBound (closedBall 0 L⁻¹) (uncurry v) q A
  div (t x) : cdiv univ (v t) x = 0
  supp {t x} : v t x ≠ 0 → t ∈ Ioo 0 1 ∧ ‖x‖ ≤ wi 0.5

abbrev Handle := (𝓡 × AsymptoticVector3) →ᵇ AsymptoticVector3

def Handle.wind (a : Handle) : Wind := curry a

abbrev Anchor := Handle × Handle

def handleBox (A : ℝ) : Set Handle := {a | Motor a.wind (e 183) A}

def anchorBox : Set Anchor := handleBox mist ×ˢ handleBox mist

/-- Strict gain on the guess box. -/
abbrev anchorGain : 𝓡 := cpowN (-(p.B 280))

/-- Disc of breeze data, pointwise. -/
def BreezeDisc (b : 𝓡 → Wind) : Prop :=
  ∀ t ∈ swTime, ∀ x ∈ swBall, Disc (fun z => b z t x)

def BreezeDist (b b' : Wind) (δ : ℝ) : Prop :=
  ∀ t ∈ swTime, ∀ x ∈ swBall, ‖b t x - b' t x‖ ≤ δ

/-! ## Return geometry and recoding -/

/-- Flattening graph and scale for the return. Height takes the whole
three-vector for convenience. -/
structure Shore where
  g : AsymptoticVector3 → 𝓡
  s : 𝓡

/-- Projection onto axes 0 and 1 as a subspace of three-space. -/
def plane (x : AsymptoticVector3) := x - Pi.single 2 (x 2)

/-- Valid shore data. The height is a small regular graph over the tangent plane;
flattening it gives graph-height coordinates for a thin return. -/
structure Shore.Good (l : Shore) : Prop where
  pos_s : 0 < l.s
  norm_s : ‖l.s‖ = ‖Rc‖⁻¹
  reg : Regular l.g
  plane_eq (x) : l.g (plane x) = l.g x
  jet (x) : JetBound (closedBall 0 ((e 215)⁻¹)) l.g x ‖rSide‖⁻¹
  lip (x y) : ‖l.g x - l.g y‖ ≤ ‖x - y‖
  zero : l.g 0 = 0

abbrev coveBall : Set AsymptoticVector3 := closedBall 0 (wi 0.70)

theorem isOpen_coveBall : IsOpen coveBall :=
  IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'

theorem zero_mem_coveBall : (0 : AsymptoticVector3) ∈ coveBall :=
  Metric.mem_closedBall_self (Real.exp_pos _).le

abbrev ReturnData := AsymptoticVector3 → AsymptoticVector3

/-- Arrival-to-side map usable by a command rule. Places the entire arrival
`coveBall` near the shore graph with controlled Jacobian, near-homothety
in the tangent coordinates, and normal thinness. Not required here to
come from actual return trajectories. -/
structure Cove (l : Shore) (B : ReturnData) : Prop where
  reg : RegularOn B coveBall
  jet (x) (hx : x ∈ coveBall) :
    JetBound (closedBall 0 (Real.exp (-(p.B 271)))) B x 1
  det (x) (hx : x ∈ coveBall) : (jacobianWithin univ B x).det = (Nscl ^ 3)⁻¹
  lip {x y} (hx : x ∈ coveBall) (hy : y ∈ coveBall) : ‖B x - B y‖ ≤ ‖l.s‖ * ‖x - y‖
  tangent {x y} (hx : x ∈ coveBall) (hy : y ∈ coveBall) :
    ‖plane (B x - B y) - l.s • plane (x - y)‖ ≤ wi 0.5 * ‖l.s‖ * ‖x - y‖
  center : ‖plane (B 0)‖ ≤ (e 170)⁻¹ * ‖l.s‖
  thin {x} (hx : x ∈ coveBall) : ‖B x 2 - l.g (B x)‖ ≤ (e 193)⁻¹

/-- Disc assumption on return data (only needed on a smaller ball;
the test point may move). -/
def CoveDisc (B : 𝓡 → ReturnData) : Prop :=
  ∀ x : 𝓡 → AsymptoticVector3, Disc x → (∀ z, ‖z‖ < 1 → ‖x z‖ ≤ (e 170)⁻¹) →
    Disc (fun z => B z (x z))

def CoveDist (B B' : ReturnData) (δ : ℝ) : Prop :=
  ∀ x ∈ coveBall, ‖B x - B' x‖ ≤ δ

/-- The return map gets encoded into small actuator corrections (with gain,
disc compatibility, and a variation bound). -/
structure Recodes (f : ReturnData → Anchor) (l : Shore) : Prop where
  gain {B} : Cove l B → f B ∈ anchorGain • anchorBox
  disc {B : 𝓡 → ReturnData} :
    (∀ z, ‖z‖ < 1 → Cove l (B z)) → CoveDisc B → Disc (fun z => f (B z))
  lip {B B' δ} : Cove l B → Cove l B' → CoveDist B B' δ →
    ‖f B - f B'‖ ≤ Real.exp (p.B 310) * δ

/-! ## The command rule -/

variable [Capacity]

/-- Issued command normalized on radius `Rc`, values in slot velocity units. -/
structure Rule where
  recode : ReturnData → Anchor
  respond : Wind → Anchor → Wave degree

/-- Rule working over the full breeze and actuator boxes. Changes can only
affect certain parts of the issued command: fixed middle, and pre-reset
part independent of the breeze for fixed actuator. -/
structure Admissible (r : Rule) (l : Shore) : Prop where
  recodes : Recodes r.recode l
  active {b a} : Breeze b → a ∈ anchorBox →
    Active tEnter tBack (r.respond b a) (e 140)
  lip {b b' a a' δ} : Breeze b → Breeze b' → a ∈ anchorBox → a' ∈ anchorBox →
    BreezeDist b b' δ → ‖a - a'‖ ≤ δ →
    ∀ t, ‖r.respond b a t - r.respond b' a' t‖ ≤ e 140 * δ
  disc {b : 𝓡 → Wind} {a : 𝓡 → Anchor} :
    (∀ z, ‖z‖ < 1 → Breeze (b z)) → (∀ z, ‖z‖ < 1 → a z ∈ anchorBox) →
    BreezeDisc b → Disc a → ∀ t, Disc (fun z => r.respond (b z) (a z) t)
  fixed {b b' a a'} : Breeze b → Breeze b' → a ∈ anchorBox → a' ∈ anchorBox →
    EqOn (r.respond b a) (r.respond b' a') (Icc tUnpack tReset)
  early {b b' a} : Breeze b → Breeze b' → a ∈ anchorBox →
    EqOn (r.respond b a) (r.respond b' a) (Iic tReset)

/-- From `launch` on, suppression on the main region relative to the desired
command `m`. Unlike the issued command, `m` is normalized on radius one. -/
def Suppresses (r : Rule) (m : Wave 2) (launch : 𝓡) : Prop :=
  ∀ ⦃b a⦄, Breeze b → a ∈ anchorBox →
    ∀ t ∈ Icc launch tBack, ∀ x, ‖x‖ ≤ scalePowerNorm (0.75 * Ex.ap) →
      ‖VJet.ceval (r.respond b a t) (Rc⁻¹ • x) - VJet.ceval (m t) x‖ ≤
        Real.exp (-(p.B 1030))

end

/-- Existence at this basic interface; no packet motion is required here. -/
class Availability : Prop where
  get [Scale] [p : Params] [Capacity] [FarApart] (cap : p.K 1040 ≤ degree)
      {l : Shore} {m : Wave 2} :
    l.Good → Active tTurn tReset m (e 210) →
    ∃ r, Admissible r l ∧ Suppresses r m tTurn

end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes
