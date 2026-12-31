module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Reel
import OAI.Analysis.AsymptoticField.ChangeOfChart


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

abbrev XA := AsymptoticVector3 × Relay.Ang

/-- Position and frame (Jacobian on sections), with launch vorticity flux. -/
structure Placement where
  Y : Pt → AsymptoticVector3
  F : Pt → AsymptoticMatrix3
  /-- curl flux in the hats -/
  η : XA → AsymptoticVector3

structure Scene where
  g : Deck
  actual : Placement
  /-- entrance to the rough chamber -/
  enter : 𝓡
  /-- at and after the meeting, both calendars are running, with actual and
  virtual positions agreeing on the active mask -/
  meet : 𝓡
  /-- prefix/suffix delimiter -/
  pivot : 𝓡
  /-- active mask; all relevant momentum supports should be inside this in labels -/
  active : Set AsymptoticVector3
  /-- Depth weight for the prefix argument (a price). -/
  depth : 𝓡 → ℝ

namespace Scene

variable (s : Scene)

/-- Virtual placement; the same curl flux as in actual labels. -/
def virtual : Placement := ⟨s.g.leaf, s.g.F, s.actual.η⟩

/-- Same deck coordinates on another time interval. -/
def stage (i j : 𝓡) : Deck := {s.g with start := i, stop := j}

/-- Through the whole rough chamber. -/
abbrev showtime : Deck := s.stage s.enter s.g.stop

def prefixTime : Set 𝓡 := Icc s.enter s.pivot
def tailTime : Set 𝓡 := Icc s.meet s.g.stop
def aft : Set 𝓡 := Icc s.pivot s.g.stop

/-- Probe-free placement by averaging. -/
def muted : Placement where
  Y p := intervalIntegral 0 1 (Deck.cycle s.actual.Y p)
  F p := intervalIntegral 0 1 (Deck.cycle s.actual.F p)
  η p := intervalIntegral 0 1 fun ξ => s.actual.η (p.1, p.2 + Pi.single Relay.probe ξ)

end Scene

/-! ## Geometry hypotheses -/

variable [param : Params]

/-- Common notation in these files for prices $[q]$. -/
abbrev fee (q : ℚ) := Real.exp (param.B q)

/-- Probe-oscillation smallness uses division by the square root of [900]. -/
abbrev pool := Real.sqrt (fee 900)
abbrev ripple := fee 878 / pool

/-- A width for moving horizontally and in angle. -/
def hops : Set XA :=
  {h | h.1 2 = 0 ∧ ‖h.1‖ ≤ Real.exp (-horiz) ∧
    ∀ i, ‖h.2 i‖ ≤ Real.exp (-Deck.angleRate i)}

lemma hops_zero : (0 : XA) ∈ hops :=
  ⟨rfl, norm_zero.trans_le (Real.exp_pos _).le, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩

lemma hops_cap {v : XA} (hv : v ∈ hops) {b h} : (0, v) ∈ Deck.cap b h := by
  refine ⟨⟨norm_zero.trans_le (Real.exp_pos _).le, fun j => ?_⟩, hv.2.2⟩
  change ‖v.1 j‖ ≤ _
  split
  · subst j
    rw [hv.1, norm_zero]
    exact (Real.exp_pos _).le
  · exact (norm_le_pi_norm ..).trans hv.2.1

lemma hops_map (t x) {b h} : PositiveOrderJetBound hops (Prod.mk t) x (Deck.cap b h) := by
  exact ((PositiveOrderJetBound.const t (Q := {0}) rfl).prod
    (PositiveOrderJetBound.id hops_zero subset_rfl)).mono
    (by rintro ⟨_, v⟩ ⟨rfl, hv⟩; exact hops_cap hv)

/-- Stability of a client workspace under small horizontal shifts. -/
def Room (S : Set AsymptoticVector3) : Prop :=
  IsOpen S ∧ ∀ x ∈ S, ∀ h, (h, 0) ∈ hops → x + h ∈ S

/-- On a lane there is a direction on which all the phase increments are
linear with very separated frequencies. -/
def LoudAt (φ : AsymptoticVector3 → Relay.Ang) (x : AsymptoticVector3) : Prop :=
  ∃ (e : AsymptoticVector3) (a : Relay.Ang), (e, 0) ∈ hops ∧
    (∀ t : 𝓡, ‖t‖ ≤ 1 → φ (x + t • e) = φ x + t • a) ∧
    (∀ i, fee 701 ≤ ‖a i‖) ∧
    ∀ i j, i < j → ‖a i‖ * Real.exp (Deck.angleRate i) * fee 701 ≤ ‖a j‖

/-- Common hypotheses of the stage. Includes
the relation (`spin`) between launch vorticity
and the action of `B` for an inviscid return on deck. -/
structure Stagecraft (s : Scene) : Prop where
  enter : s.enter ≤ s.meet
  start : s.g.start ≤ s.meet
  meet : s.meet < s.pivot
  stop : s.pivot ≤ s.g.stop
  short : ‖s.g.stop - s.enter‖ ≤ 1
  shortDeck : ‖s.g.stop - s.g.start‖ ≤ 1
  space : OpenRep s.g.W
  room : Room s.g.W
  rim : ∀ x ∈ s.g.W, Metric.ball x (fee 811)⁻¹ ⊆ s.g.W
  active : Room s.active
  sub : s.active ⊆ s.g.core
  inlay : MovingDomain.Inset s.g.W s.g.core
  phase : RegularOn s.g.phase s.g.W
  phaseJet : ∃ r : ℝ, 0 < r ∧ ∃ C, ∀ x ∈ s.g.W,
    JetBound (Metric.closedBall 0 r) s.g.phase x C
  loud : ∀ x ∈ s.active ∩ s.g.lanes, LoudAt s.g.phase x
  spin : ∀ t ∈ s.g.span, ∀ x ∈ s.g.W, ∀ θ a,
    s.g.B (t, x, θ) *ᵥ a = -crossProduct a (s.actual.η (x, θ))
  delta : ∀ z ∈ s.g.zone, s.g.delta z ∈
    Icc ((fee 878 * Real.sqrt (fee 900))⁻¹) (fee 901)

namespace Stagecraft

variable {s : Scene}

lemma margin (h : Stagecraft s) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s.g.W, Metric.ball x r ⊆ s.g.W :=
  ⟨_, inv_pos.mpr (Real.exp_pos _), h.rim⟩

lemma inset (h : Stagecraft s) : MovingDomain.Inset s.g.W s.active := h.inlay.right h.sub

lemma inner (h : Stagecraft s) : s.active ⊆ s.g.W := h.inset.sub

end Stagecraft

/-- Ordinary placement conditions. -/
structure Play (g : Deck) (active : Set AsymptoticVector3) (p : Placement) (b h : ℝ) : Prop where
  Y : g.Symbol b h p.Y
  F : g.Symbol b h p.F
  η : g.Symbol b h (fun z => p.η z.2)
  supported : ∀ x ∈ g.W \ active, ∀ θ, p.η (x, θ) = 0
  jac : ∀ β, ∀ t ∈ g.sea b, ∀ x ∈ g.W,
    MovingDomain.frame (g.sect β p.Y) (t, x) = g.sect β p.F (t, x)
  det : ∀ z ∈ g.labels b, ‖(p.F z).det - 1‖ < 1
  inj : ∀ β, ∀ t ∈ g.sea b, InjOn (MovingDomain.freeze (g.sect β p.Y) t) g.W
  cost : ∀ t ∈ g.span, ∀ x ∈ g.W, ∀ θ,
    ‖p.F (t, x, θ)‖ ≤ fee 878 ∧ ‖p.η (x, θ)‖ ≤ fee 878

/-- Small increments for composition with a smooth ambient field. -/
def Steps (p : Placement) (T : Set 𝓡) (W : Set AsymptoticVector3) : Prop :=
  ∀ t ∈ T, ∀ x ∈ W, ∀ θ, ∀ d ∈ hops,
    ‖p.Y (t, (x, θ) + d) - p.Y (t, x, θ)‖ ≤ (fee 705)⁻¹

/-- Passive join certificate, local version. At a point $x$ either the
placements agree locally, or one can identify a point $x'$ with:

* Both placements quiet;
* Same position at the centers;
* Difference through horizontal increments paying for the inverse tangent
  scale, and small relative tangent change for the true placement.

`x` and `x'` here are in the deck, not on the wall. -/
def Joins (s : Scene) : Prop :=
  ∀ t ∈ s.tailTime, ∀ x ∈ s.g.W,
    (∀ᶠ y in nhds x, ∀ θ, s.actual.Y (t, y, θ) = s.virtual.Y (t, y, θ)) ∨
    ((∀ᶠ y in nhds x, y ∉ s.active ∧ ∀ θ θ', s.virtual.Y (t, y, θ) = s.virtual.Y (t, y, θ')) ∧
    ∃ x' ∈ s.g.W,
      (∀ᶠ y in nhds x', y ∉ s.active ∧
        ∀ θ θ', s.actual.Y (t, y, θ) = s.actual.Y (t, y, θ')) ∧
      s.virtual.Y (t, x, 0) = s.actual.Y (t, x', 0) ∧
      let A := (s.actual.F (t, x', 0))⁻¹
      ∀ d, (d, 0) ∈ hops →
        ‖s.virtual.Y (t, x + d, 0) - s.actual.Y (t, x' + d, 0)‖ * ‖A‖ ≤ Real.exp (-horiz) ∧
        ‖s.actual.F (t, x' + d, 0) * A - 1‖ < 1)

/-- Prefix contraction costs. -/
structure DepthFees (s : Scene) : Prop where
  depth : ∀ t ∈ s.prefixTime, s.depth t ∈ Icc (fee 811) (fee 871)
  vorticity : ∀ t ∈ s.prefixTime, ∀ x ∈ s.active, ∀ θ,
    ‖s.actual.F (t, x, θ) *ᵥ s.actual.η (x, θ)‖ ≤ fee 810.9 / s.depth t
  ratio : ∀ t ∈ s.prefixTime, ∀ t' ∈ Icc s.enter t, ∀ x ∈ s.active, ∀ θ,
    ‖s.actual.F (t', x, θ) * (s.actual.F (t, x, θ))⁻¹‖ ≤
      fee 810.9 * (s.depth t' / s.depth t) ^ 2

/-- Prefix contraction costs and through-season smallness for the mute perturbation. -/
structure Comfort (s : Scene) : Prop extends DepthFees s where
  muted_close : ∀ {t x}, t ∈ s.showtime.span → x ∈ s.g.W → ∀ θ,
    ‖s.muted.Y (t, x, θ) - s.actual.Y (t, x, θ)‖ ≤ ripple ∧
    ‖s.muted.F (t, x, θ) - s.actual.F (t, x, θ)‖ ≤ ripple ∧
    ‖s.muted.η (x, θ) - s.actual.η (x, θ)‖ ≤ ripple
  muted_jac : ∀ᶠ b in atTop, ∀ β, ∀ t ∈ s.showtime.sea b, ∀ x ∈ s.g.W,
    MovingDomain.frame (s.g.sect β s.muted.Y) (t, x) = s.g.sect β s.muted.F (t, x)
  blank : ∀ t ∈ s.showtime.span, ∀ x ∈ s.g.W \ s.active, ∀ θ θ',
    s.actual.Y (t, x, θ) = s.actual.Y (t, x, θ') ∧ s.actual.F (t, x, θ) = s.actual.F (t, x, θ')

/-- The virtual symbols have standard probe spectrum. In position the probe
oscillation is also small, needed for composition with the ambient field. -/
structure Visor (s : Scene) (b : ℝ) : Prop where
  posTame : ∀ q ∈ s.g.labels b, ∀ i,
    StdBandR (fun ξ => Deck.cycle s.g.leaf q ξ i)
  frameTame : ∀ q ∈ s.g.labels b, ∀ i j,
    StdBandR (fun ξ => Deck.cycle s.g.F q ξ i j)
  small : ∀ t ∈ s.g.span, ∀ x ∈ s.g.W, ∀ θ ξ,
    ‖Deck.cycle s.g.leaf (t, x, θ) ξ - s.g.leaf (t, x, θ)‖ ≤ (fee 705)⁻¹

structure House (s : Scene) : Prop extends Stagecraft s, Comfort s where
  enterPlay : ∃ b h, Play s.showtime s.active s.actual b h ∧
    (∀ z ∈ s.showtime.labels b, (s.actual.F z).det = 1)
  replay : ∃ b h, Play s.g s.active s.virtual b h ∧ Visor s b ∧
    (∀ z ∈ s.g.labels b, (s.g.F z).det = 1)
  steps : Steps s.actual s.prefixTime s.active
  stepsReplay : Steps s.virtual s.g.span s.g.W
  joins : Joins s

lemma House.agree {s : Scene} (h : House s) : ∀ t ∈ s.tailTime, ∀ x ∈ s.active, ∀ θ,
    s.actual.Y (t, x, θ) = s.virtual.Y (t, x, θ) := by
  intro t ht x hx
  rcases h.joins t ht x (h.inner hx) with eq | ⟨g, _⟩
  · exact eq.self_of_nhds
  exact (g.self_of_nhds.1 hx).elim

/-! ## Invitations to read rough data

Cases:
1. echo: rough launch but sharp first-probe price,
2. curb: early ambient forcing (no model to compare with),
3. air: pressure drive (supported after the pivot),
4. cast: actuator,
5. known: compare with an exact model,
6. dark: the empty invitation.

Actuator uses exact models through the prefix, both on the actual
calendar (`k`) and on the virtual one (`kv`). Known uses the same
model (`k`) for virtual as well, but needs its virtual-stage regularity
only on the tail.
-/

abbrev Stream := Tx → AsymptoticVector3
abbrev PacketField := Pt → AsymptoticVector3

inductive Invitation where
  | echo
  | curb (wind : Stream)
  | air (wind : Stream)
  | cast (k kv pulse : PacketField)
  | known (k : PacketField) (wind : Stream)
  | dark

/-- Physical momentum along a section. To have ‘compact’ support in
applications (in our `Inset` sense). -/
def mass (s : Scene) (p : Placement) (k : PacketField) (β : Relay.Ang) : Stream :=
  let Y := s.g.sect β p.Y
  let m := s.g.sect β fun z => (p.F z)⁻¹ᵀ *ᵥ k z
  fun z => MovingDomain.put s.g.W (MovingDomain.freeze Y z.1) (MovingDomain.freeze m z.1) z.2

def emit (m : Stream) : Stream :=
  fun z => NearlyInternal.cLeray (MovingDomain.freeze m z.1) z.2

/-- Pull the projected velocity back to the hats. -/
def selfVel (s : Scene) (p : Placement) (k : PacketField) : PacketField :=
  fun z => emit (mass s p k (z.2.2 - s.g.phase z.2.1)) (z.1, p.Y z)

def pull (p : Placement) (wind : Stream) : PacketField :=
  fun z => wind (z.1, p.Y z)

namespace Invitation

/-- Ambient velocity for prefix billing (at occupied sites). -/
def front : Invitation → Stream
  | .curb w | .known _ w => w
  | _ => 0

/-- Ambient velocity for suffix billing (at occupied sites). -/
def back : Invitation → Stream
  | .air w | .known _ w => w
  | _ => 0

variable (s : Scene)

/-- Readable ambient velocity in actual labels; only tested on active labels. -/
structure Readable (T : Set 𝓡) (wind : Stream) : Prop where
  reg : RegularOn (pull s.actual wind) (T ×ˢ (s.active ×ˢ univ))
  jet : ∃ C, ∀ t ∈ T, ∀ x ∈ s.active, ∀ θ,
    JetBound hops (MovingDomain.freeze (pull s.actual wind) t) (x, θ) C

/-- Model on the actual season through a given time (at least the pivot). -/
structure Role (last : 𝓡) (k : PacketField) (wind : Stream) : Prop where
  reg : ∃ b h, let g := s.stage s.enter last
    g.Symbol b h k ∧
    ∀ t ∈ g.sea b, ∀ x ∈ s.g.W \ s.active, ∀ θ, k (t, x, θ) = 0
  ambient : Readable s (Icc s.enter last) wind
  law : ∀ t ∈ Icc s.enter last, ∀ x ∈ s.active, ∀ θ,
    let v := selfVel s s.actual k + pull s.actual wind
    k (t, x, θ) = k (s.enter, x, θ) +
      intervalIntegral s.enter t fun u =>
        crossProduct ((s.actual.F (u, x, θ))⁻¹ *ᵥ v (u, x, θ)) (s.actual.η (x, θ))

/-- Model regularity on the virtual deck through a (possibly short) interval. -/
def Script (i j : 𝓡) (k : PacketField) : Prop :=
  ∃ b h, let g := s.stage i j
    g.Vector b h k ∧ g.Vector b h (selfVel s s.virtual k) ∧
    ∀ t ∈ g.sea b, ∀ x ∈ g.W \ s.active, ∀ θ, k (t, x, θ) = 0

structure Known (k : PacketField) (wind : Stream) : Prop where
  role : Role s s.g.stop k wind
  script : Script s s.meet s.g.stop k

/-- Cast both virtual and actual. Pulse is time independent on the span;
the virtual equation need only hold through the pivot. -/
structure Actor (k kv pulse : PacketField) : Prop where
  role : Role s s.pivot k 0
  tiny : ∀ x ∈ s.active, ∀ θ, ‖k (s.enter, x, θ)‖ ≤ fee 900 ^ (-0.49 : ℝ)
  script : Script s s.g.start s.pivot kv
  agree : ∀ t ∈ Icc s.meet s.pivot, ∀ x ∈ s.active, ∀ θ,
    k (t, x, θ) = kv (t, x, θ)
  pulse : ∀ t ∈ s.g.span, ∀ x ∈ s.g.W, ∀ θ,
    pulse (t, x, θ) = kv (s.g.start, x, θ)
  law : ∀ t ∈ Icc s.g.start s.pivot, ∀ x ∈ s.active, ∀ θ,
    kv (t, x, θ) = kv (s.g.start, x, θ) +
      intervalIntegral s.g.start t fun u =>
        crossProduct ((s.g.F (u, x, θ))⁻¹ *ᵥ selfVel s s.virtual kv (u, x, θ)) (s.actual.η (x, θ))

/-- Room for evaluating a smooth physical ambient field. -/
def tube (p : Placement) (T : Set 𝓡) (W : Set AsymptoticVector3) : Set Tx :=
  {z | z.1 ∈ T ∧ ∃ x ∈ W, ∃ θ,
    ‖z.2 - p.Y (z.1, x, θ)‖ ≤ (fee 704)⁻¹}

structure Broadcast (U : Set Tx) (wind : Stream) : Prop where
  reg : RegularOn wind U
  spatial : ∃ C, ∀ z ∈ U,
    JetBound (Metric.closedBall 0 (fee 704)⁻¹) (MovingDomain.freeze wind z.1) z.2 C

/-- Wind to be used through the prefix (with zero after that). -/
def Curb (wind : Stream) : Prop :=
  let U := tube s.actual s.prefixTime s.active
  Broadcast U wind ∧
  ∀ z ∈ U, ‖wind z‖ ≤ fee 552 / s.depth z.1 ^ (1.3 : ℝ)

/-- For this call, the proxy doubles as the exact pressure incident.
Need its regularity and harmonicity on the virtual deck. -/
def Air (wind : Stream) : Prop :=
  ∃ b, let U := tube s.virtual (s.g.sea b) s.g.W
    Broadcast U wind ∧
    (∃ C r, 0 < r ∧ ∀ z ∈ U, JetBound (Metric.closedBall 0 r) wind z C) ∧
    ∀ t ∈ s.g.sea b, ∀ x ∈ s.g.W, ∀ θ,
      let y := s.g.leaf (t, x, θ)
      let f := MovingDomain.freeze wind t
      cdiv univ f y = 0 ∧ ccurl univ f y = 0 ∧
      (t ∈ Icc s.g.start s.pivot → f y = 0)

def Valid : Invitation → Prop
  | .echo => True
  | .curb w => Curb s w
  | .air w => Air s w
  | .cast k kv q => Actor s k kv q
  | .known k w => Known s k w
  | .dark => True

/-- Relay artifact on the aft voyage.

On it the emission of `M` (and in particular its restriction outside
the image of section zero) can be billed using a leaf candidate with
defect cost $d$. -/
def Relayable (wind : Stream) (pulse : PacketField) (M : Stream) (d : ℝ) : Prop :=
  ∀ᶠ b in atTop, ∀ᶠ h in atTop, ∃ (p : Post) (l : Leaf),
    Candidate s.g b h p l ∧
    s.g.Costs (l.defect s.g pulse) d ∧
    p.inc = wind ∧
    ∀ t ∈ s.aft, ∀ y, p.out (t, y) = emit M (t, y)

def Cheap (M : Stream) (C : 𝓡 → ℝ) : Prop :=
  ∀ t ∈ s.prefixTime, ∀ y, ‖emit M (t, y)‖ ≤ C t

def Price (ζ : ℝ) (M : Stream) : Invitation → Prop
  | .echo => Cheap s M (fun _ => fee 881) ∧ Relayable s 0 0 M (fee 880.9)
  | .curb _ => Cheap s M (fun t => fee 553 / s.depth t ^ (1.3 : ℝ)) ∧ Relayable s 0 0 M (fee 880.9)
  | .air w => Cheap s M (fun _ => ζ) ∧ Relayable s w 0 M ζ
  | .cast _ _ q => Cheap s M (fun _ => fee 900 ^ (-0.48 : ℝ)) ∧ Relayable s 0 q M ζ
  | .known k _ => M = mass s s.actual k 0
  | .dark => M = 0

end Invitation

/-- Predicted compact momentum on the entire rough chamber. -/
structure Forecast (s : Scene) (i : Invitation) (ζ : ℝ) (M : Stream) : Prop where
  reg : RegularOn M (s.showtime.span ×ˢ univ)
  support : ∀ t ∈ s.showtime.span, ∀ y, M (t, y) ≠ 0 →
    y ∈ MovingDomain.freeze (s.g.sect 0 s.actual.Y) t '' s.active
  price : i.Price s ζ M

/-!
## Installing the placements

Conversion interface from the actual and virtual footage in offset coordinates.

To supply `House`:

* `Dressed` — virtual-on-deck and non-geometric inputs;
* `Gear` — screen geometry, actual-on-deck, prefix prices;
* footprint: `VR.Ready` actual, `VR.Look` virtual on a common workspace and
  through the showtime and virtual seasons (see `Covers`);
* passive seam on the latter workspace between the two footages,
  through tail times.

`Marked` is the part used to connect realized geometry to `Seats`.
-/

/-- The footage samples the placements in offset sections. -/
def Places (g : Deck) (p : Placement) (y : VR.Footage) : Prop :=
  ∃ b, ∀ t ∈ g.sea b, ∀ x ∈ g.W, ∀ β,
    g.sect β p.Y (t, x) = y.Y (t, x, β) ∧ g.sect β p.F (t, x) = y.F (t, x, β)

/-- Marker and slope agreement, and placing on the actual span. -/
structure Marked (s : Scene) (v : VR.Screen) (y : VR.Footage) (l : VR.Stage) : Prop where
  work {x} : x ∈ s.g.W → v.C x ≤ -0.4
  a {x} : v.A x ≤ 0.4 → x ∈ s.active
  b {x} : v.B x ≤ 0.4 → x ∈ s.active
  lanes {x} : v.A x ≤ 0.4 → x ∈ s.g.lanes
  phase {x} : v.A x ≤ 0.4 → ∀ d, (d, 0) ∈ hops →
    s.g.phase (x + d) - s.g.phase x = v.phase x d
  placed : Places s.showtime s.actual y
  curl : ∀ x ∈ s.g.W, ∀ β,
    s.actual.η (x, s.g.phase x + β) = l.η (x, β)

/-- Gear for working on actual footage. Includes prefix prices. -/
structure Gear (s : Scene) (v : VR.Screen) (y : VR.Footage) (l : VR.Stage) : Prop
    extends Marked s v y l, DepthFees s

/-- Virtual placement on the deck, and additional certificates. -/
structure Dressed (s : Scene) (j : VR.Footage) : Prop extends Stagecraft s where
  placed : Places s.g s.virtual j

/-- Footage through the seasons in question. -/
def Covers (s : Scene) (v : VR.Screen) (Ω : Set AsymptoticVector3)
    (y j : VR.Footage) (l : VR.Stage) : Prop :=
  (∃ I R, VR.Ready v I Ω R y l ∧ ∃ b, s.showtime.sea b ⊆ I) ∧
  (∃ I R, VR.Look v I Ω R j ∧ IsOpen I ∧ ∃ b, s.g.sea b ⊆ I)

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
