module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotSpot

/-!
# Working with a spot

Here is a collection of lemmas for working on spots, as a
contract `Pen.SpotTheory`. See `K.Slot.Spot` for the phases,
badge, etc. (ADS bchirp).

* `Snap.SpotAPI`: lemmas for one pen snapshot, including deck
  compatibility, prices, footprints of waves. Deck compatibility
  works on all lit spots, including for glyph data. For example,
  even if sampling far up the ruling and on a *different* launch,
  if that sample is lit then we can still track compatibility for
  sampling an ink there.
* `Snap.SpotFamily`: lemmas also for variation across these
  snapshots.
* `SpotTheory.family` gives this API.
* All of this is in the zoom. The exact equalities are important!
  For instance, varying a spot on a wing on a suitable scale may
  provide a whole ruling strip with slot intact and the **same**
  weights throughout. And in the payment lemmas we need both:
  the total charge *is* an exact soft phase; and it is approximated
  by a particularly simple phase in a scheme with no sampling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc DSL

variable [Zoom] {s : Staff}

namespace Snap

/-! ## Readings and rates -/

section
variable (k : Key) (r : Stave.Gear) (p : Snap s K) (e : Bool) (i : s.Lane) (q q' : Spot)
open SlotAperture
local notation "b" => p.badge e i q
local notation "b'" => p.badge e i q'
local notation "W" => p.wing e

/-- Status in a lane when its taper is active. -/
structure SpotSlot : Prop where
  trust : (b).trust = 1
  v : |(b).v| ≤ 2.5
  r (j) : |(b).r j| ≤ 0.40
  v_eq : cfrac (q.t - Badge.center i) = (b).v * Badge.step s.lanes
  rv_eq : cfrac (p.mill.slot * (b).v) = (b).r 0
  ry_eq (j) : cfrac ((W).knit q.l j + p.mill.off j * (b).v0) = (b).r j.succ
  v0_integer : IntK (p.mill.slot * (b).v0)
  knit_integer : (W).Lit q.a →
    ∀ j, IntK ((W).knit (b).l0 j + p.mill.off j * (b).v0)
  unique {j} : (p.badge e j q).taper ≠ 0 → i = j

/-- Global laws about these apertures. -/
structure SpotBadge : Prop where
  glow : (b).glow ∈ Set.Icc 0 1
  taper : (b).taper ∈ Set.Icc 0 1
  trust : (b).trust ∈ Set.Icc 0 1
  flare : (p.record e i q).flare ∈ Set.Icc 0 1
  lit : (p.record e i q).flare ≠ 0 → (W).Lit (p.sample e i q).2
  glow_ok : (b).glow ≠ 0 → (b).OK
  taper_one : (b).OK → (b).taper = 1
  on : (b).taper ≠ 0 → p.SpotSlot e i q
  v_price : Price 0 (b).v
  r_price : Price 0 (b).r
  v0_price : Price 0 (b).v0
  v0_sub : Price (k.w 100000) ((b).v0 - (b).v)

/-- Payment estimates at a lit spot. -/
structure SpotPayment : Prop where
  mesh : clipMat p.mill.clip ((W).mesh q.l) = ((W).mesh q.l)⁻¹
  l0_sub : Price (k.w 44999) ((b).l0 - q.l)
  lit : (W).Lit ((b).l0, q.r)
  z0_sub : Price (k.w 44999) ((b).z0 - q.z)
  leg : Price (k.w 44999) ((W).leg ((b).l0, (b).v0) - (W).leg (q.l, (b).v))
  mix_symm : (p.mix e i q).IsSymm
  mix : Price (-k.w 1001) (p.mix e i q)
  mix_sub : Price (k.w 44999)
    (p.mix e i q - (p.mill.B • ((W).p q.l - (b).v • (W).q q.l) + (p.mill.paint i).D))
  weights : Price 0 (p.weights e i q)
  weights_sub : Price (k.w 199999) (p.weights e i q - (p.mill.paint i).wt)
  solo : s.solo i = true → p.weights e i q = (p.mill.paint i).wt
  balance : s.solo i = false →
    Balance (p.mill.paint i).t (p.weights e i q) (p.mill.n⁻¹ • p.mix e i q)
  half : (p.mill.paint i).optic = true →
    momentH (p.weights e i q) = momentH (p.mill.paint i).wt
  total : s.solo i = false →
    (∑ j, p.phases e i q j) = contract ((W).w q.z q.a) (p.mix e i q)

/-- Rates in a posed window, and approximation by a chirp with a simple signature. -/
structure SpotRates : Prop where
  travel {v} : Price 0 v → Price (-k.w 400001) (p.travel e i v q)
  phase (c) : Price (-k.w 400001) (p.phase e i c q)
  approximate :
    let y := (W).warp.slope q.a
    let signature := (y - (b).v) * (W).warp.g (q.l,y) - (W).leg (q.l,y)
    Price (k.w 19999)
      (contract ((W).w q.z q.a) (p.mix e i q) -
        (p.mill.B * signature + contract ((W).w 0 q.a) (p.mill.paint i).D))

/-- Phase formula in terms of moments with multiplicities. -/
structure SpotCharges : Prop where
  expand (c) :
    let wt := counts (p.weights e i q) c
    let t := (p.mill.paint i).t
    p.phase e i c q = p.mill.n *
      (momentA wt * ((W).u q.z q.l - (W).u (b).z0 (b).l0) / p.mill.α ^ 2 +
        dotProduct (momentT t wt) (fun j => q.l j.succ - (b).l0 j.succ) / p.mill.α +
        contract ((W).w q.z q.a) (momentL t wt))
  add (c d) : p.phase e i (c+d) q = p.phase e i c q + p.phase e i d q
  sub (c d) : p.phase e i (c-d) q = p.phase e i c q - p.phase e i d q
  sub_label {c d : Voice} : c.label = d.label →
    p.phase e i c q - p.phase e i d q = ((c 0 - d 0 : ℤ) : K) * ∑ j, p.phases e i q j

/-- Stability of a slot under motion from a lit spot where in badge. -/
structure SpotFreeze : Prop where
  ok : (b').OK
  v0 : (b').v0 = (b).v0
  l0 : (b').l0 = (b).l0
  psi : (b').psi = (b).psi
  z0 : (b').z0 - (b).z0 = Wing.sign e * (p.clkT e q' - p.clkT e q)
  mix : p.mix e i q' = p.mix e i q
  weights : p.weights e i q' = p.weights e i q

/-- Badge and phase compatibility. -/
structure SpotDeckLane : Prop where
  trust : (b).trust = (b').trust
  v : (b).v = (b').v
  r : (b).r = (b').r
  ok : (b).OK ↔ (b').OK
  live : p.live e i q ↔ p.live e i q'
  taper : (b).taper = (b').taper
  glow : (b).glow = (b').glow
  v0 : (b).v0 = (b').v0
  l0 : (b).l0 - (b').l0 = q.l - q'.l
  z0 : (b).z0 - (b').z0 = q.z - q'.z
  psi : (b).psi = (b').psi
  mix : p.mix e i q = p.mix e i q'
  weights : p.weights e i q = p.weights e i q'
  travel (v) : p.travel e i v q = p.travel e i v q'
  phases : p.phases e i q = p.phases e i q'
  phase (c) : p.phase e i c q = p.phase e i c q'
  copy (c) : p.copy e i c q = p.copy e i c q'
  rep (h) : p.rep e i h q = p.rep e i h q'
  sample_z : (p.sample e i q).1 - (p.sample e i q').1 = q.z - q'.z
  sample : (W).Lit (p.sample e i q).2 →
    (W).Mate (p.sample e i q).2 (p.sample e i q').2
  record : (p.record e i q).Matches (p.record e i q')

/-- Compatibility of spots. -/
structure SpotDeck : Prop where
  mate : (W).Mate q.a q'.a
  z : IntK (q.z - q'.z)
  t : IntK (q.t - q'.t)
  clkT : IntK (p.clkT e q - p.clkT e q')
  clkM : IntK (p.clkM e q - p.clkM e q')
  hit : p.hit e q = p.hit e q'
  center : p.center e q = p.center e q'
  face : p.face e q ↔ p.face e q'
  lane (j) : p.SpotDeckLane e j q q'

end

/-! ## Lifting and widths -/

/-- Lifting lemmas on readings. -/
structure SpotLifts {X R : Type} [Reps X R] (P : X → Snap s K) (Q : X → Spot) : Prop where
  hit (e) : Lifts (fun x => (P x).hit e (Q x))
  center (e) : Lifts (fun x => (P x).center e (Q x))
  clkT (e) : Lifts (fun x => (P x).clkT e (Q x))
  clkM (e) : Lifts (fun x => (P x).clkM e (Q x))
  trust (e i) : Lifts (fun x => ((P x).badge e i (Q x)).trust)
  v (e i) : Lifts (fun x => ((P x).badge e i (Q x)).v)
  r (e i) : Lifts (fun x => ((P x).badge e i (Q x)).r)
  v0 (e i) : Lifts (fun x => ((P x).badge e i (Q x)).v0)
  l0 (e i) : Lifts (fun x => ((P x).badge e i (Q x)).l0)
  z0 (e i) : Lifts (fun x => ((P x).badge e i (Q x)).z0)
  psi (e i) : Lifts (fun x => ((P x).badge e i (Q x)).psi)
  taper (e i) : Lifts (fun x => ((P x).badge e i (Q x)).taper)
  glow (e i) : Lifts (fun x => ((P x).badge e i (Q x)).glow)
  mix (e i) : Lifts (fun x => (P x).mix e i (Q x))
  weights (e i) : Lifts (fun x => (P x).weights e i (Q x))
  travel (e i v) : Lifts (fun x => (P x).travel e i v (Q x))
  phases (e i) : Lifts (fun x => (P x).phases e i (Q x))
  phase (e i c) : Lifts (fun x => (P x).phase e i c (Q x))
  sample (e i) : Lifts (fun x => (P x).sample e i (Q x))
  take (e i) : Lifts (fun x => ((P x).record e i (Q x)).take)
  leg (e i) : Lifts (fun x => ((P x).record e i (Q x)).leg)
  flare (e i) : Lifts (fun x => ((P x).record e i (Q x)).flare)
  record_psi (e i) : Lifts (fun x => ((P x).record e i (Q x)).psi)
  copy (e i c) : Lifts (fun x => (P x).copy e i c (Q x))
  rep (e i h) : Lifts (fun x => (P x).rep e i h (Q x))

/-- Width lemmas on readings; copies will need the finer scale. -/
structure SpotHol {X : Type} [Arcs X] (P : X → Snap s K) (e : Bool)
    (Q : X → Spot) (D : Set X) : Prop where
  hit : Hol (fun x => (P x).hit e (Q x)) D
  center : Hol (fun x => (P x).center e (Q x)) D
  clkT : Hol (fun x => (P x).clkT e (Q x)) D
  clkM : Hol (fun x => (P x).clkM e (Q x)) D
  trust (i) : Hol (fun x => ((P x).badge e i (Q x)).trust) D
  v (i) : Hol (fun x => ((P x).badge e i (Q x)).v) D
  r (i) : Hol (fun x => ((P x).badge e i (Q x)).r) D
  v0 (i) : Hol (fun x => ((P x).badge e i (Q x)).v0) D
  l0 (i) : Hol (fun x => ((P x).badge e i (Q x)).l0) D
  z0 (i) : Hol (fun x => ((P x).badge e i (Q x)).z0) D
  psi (i) : Hol (fun x => ((P x).badge e i (Q x)).psi) D
  taper (i) : Hol (fun x => ((P x).badge e i (Q x)).taper) D
  glow (i) : Hol (fun x => ((P x).badge e i (Q x)).glow) D
  mix (i) : Hol (fun x => (P x).mix e i (Q x)) D
  weights (i) : Hol (fun x => (P x).weights e i (Q x)) D
  travel (i v) : Hol (fun x => (P x).travel e i v (Q x)) D
  phases (i) : Hol (fun x => (P x).phases e i (Q x)) D
  phase (i c) : Hol (fun x => (P x).phase e i c (Q x)) D
  sample (i) : Hol (fun x => (P x).sample e i (Q x)) D
  take (i) : Hol (fun x => ((P x).record e i (Q x)).take) D
  leg (i) : Hol (fun x => ((P x).record e i (Q x)).leg) D
  flare (i) : Hol (fun x => ((P x).record e i (Q x)).flare) D
  record_psi (i) : Hol (fun x => ((P x).record e i (Q x)).psi) D

section
variable (k : Key) (p p' : Snap s K) (e : Bool) (i : s.Lane) (q q' : Spot)
local notation "b" => p.badge e i q
local notation "b'" => p'.badge e i q'

/-- Variation under joint spectator-spot shifts. -/
structure SpotMove : Prop where
  ok : (b).OK ↔ (b').OK
  trust : High 0 ((b').trust - (b).trust)
  v : High (k.w 100000) ((b').v - (b).v)
  r : High 0 ((b').r - (b).r)
  v0 : High (k.w 100000) ((b').v0 - (b).v0)
  l0 : High (k.w 44999) ((b').l0 - (b).l0)
  z0 : High (k.w 44999) ((b').z0 - (b).z0)
  sample : High (k.w 44999) (p'.sample e i q' - p.sample e i q)

end

/-! ## Snapshot API -/

/-- Information on a face. -/
structure SpotFace (r : Stave.Gear) (p : Snap s K) (e : Bool) (q : Spot) : Prop where
  face : p.face e q
  lit : (p.wing e).Lit q.a
  light : (p.wing e).chart.light q.a = 1
  pad : High 0 ((p.wing e).chart.pad (p.hit e q) - 1)
  positive : q.z ∈ r.positive
  band : q.z ∈ r.band 0.25 0.75
  window : q.z ∈ r.window
  posed : (p.wing e).Posed r p.nom q.z q.a

/-- Spot lemmas at one snapshot. -/
structure SpotAPI (k : Key) (r : Stave.Gear) (p : Snap s K) : Prop where
  rich : p.stave.Rich r p.nom
  badged : p.mill.Badged k r
  charges (e i q) : p.SpotCharges e i q
  badge (e i q) : p.SpotBadge k e i q

  face {e q} : p.face e q → p.SpotFace r e q
  payment {e} {q : Spot} : (p.wing e).Lit q.a → ∀ i, p.SpotPayment k e i q
  rates {e} {q : Spot} : (p.wing e).Lit q.a → q.z ∈ r.band (-1) 1 → ∀ i, p.SpotRates k e i q

  freeze {e i} {q q' : Spot} : (p.wing e).Lit q.a → (p.badge e i q).OK →
    q'.l ∈ disc (k.w 100000) q.l → q'.t ∈ disc (k.w 100000) q.t →
    p.SpotFreeze e i q q'

  deck {e} {q q' : Spot} : (p.wing e).Mate q.a q'.a →
    IntK (q.z - q'.z) → IntK (q.t - q'.t) →
    p.SpotDeck e q q'

  compare {e x ct cm} {q q' : Spot} :
    p.fit e x ct cm q → (p.wing e).Lit q.a →
    p.fit e x ct cm q' → (p.wing e).Lit q'.a →
    p.SpotDeck e q q'

  separate (mast : r.tiled = true → ∃ m : Mast, m.Legal r p.stave)
      {x ct e e'} {q q' : Spot} :
    (p.wing e).Lit q.a → q.z ∈ r.positive → x = p.hit e q → IntK (ct - p.clkT e q) →
    (p.wing e').Lit q'.a → q'.z ∈ r.positive → x = p.hit e' q' → IntK (ct - p.clkT e' q') →
    e = e'

  face_iff {e x ct} {q : Spot} : (p.wing e).Lit q.a →
    x = p.hit e q → IntK (ct - p.clkT e q) →
    (p.face e q ↔ p.maskFoot e x ct)
  live_iff {e x ct cm} {q : Spot} : (p.wing e).Lit q.a → p.fit e x ct cm q →
    ∀ i, (p.live e i q ↔ p.hardFoot e i x ct cm)

  exact_fit {e x ct cm} {q : Spot} : (p.wing e).Lit q.a → p.fit e x ct cm q →
    ∃ q', p.SpotDeck e q q' ∧ q.a = q'.a ∧
      x = p.hit e q' ∧ ct = p.clkT e q' ∧ cm = p.clkM e q'

  lifts : SpotLifts (fun _ => p) (fun x => x)
  hol {e} {q : Spot} : (p.wing e).Lit q.a →
    SpotHol (fun _ => p) e (fun x => x) (disc (k.w 100000) q)
  move {e} {q q' : Spot} : (p.wing e).Lit q.a → q' ∈ disc (k.w 100000) q →
    ∀ i, p.SpotMove k p e i q q'
  copy_hol {e} {q : Spot} : (p.wing e).Lit q.a → q.z ∈ r.window →
    ∀ i c, Hol (p.copy e i c) (disc (k.w 400002) q)

  face_wide {q q' : Spot} : q' ∈ disc r.b q → ∀ e, (p.face e q ↔ p.face e q')
  live_wide {q q' : Spot} : q' ∈ disc (k.w 100000) q →
    ∀ e i, (p.live e i q ↔ p.live e i q')
  mask_wide {x x' ct ct'} : (x', ct') ∈ disc (k.w 20001) (x, ct) →
    ∀ e, (p.maskFoot e x ct ↔ p.maskFoot e x' ct')
  hard_wide {x x' ct ct' cm cm'} : (x', ct', cm') ∈ disc (k.w 400001) (x, ct, cm) →
    ∀ e i, (p.hardFoot e i x ct cm ↔ p.hardFoot e i x' ct' cm')

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Spot lemmas for a family. -/
structure SpotFamily (k : Key) (r : Stave.Gear) (p : V → Snap s K) : Prop where
  at_snap (v) : (p v).SpotAPI k r
  lifts : SpotLifts (fun x : V × Spot => p x.1) Prod.snd
  hol {v e} {q : Spot} : ((p v).wing e).Lit q.a →
    SpotHol (fun x : V × Spot => p x.1) e Prod.snd (disc (k.w 100000) (v, q))
  move {v v' e} {q q' : Spot} : ((p v).wing e).Lit q.a →
    (v', q') ∈ disc (k.w 100000) (v, q) →
    ∀ i, (p v).SpotMove k (p v') e i q q'
  copy_hol {v e} {q : Spot} : ((p v).wing e).Lit q.a → q.z ∈ r.window →
    ∀ i c, Hol (fun x : V × Spot => (p x.1).copy e i c x.2) (disc (k.w 400002) (v,q))

  face_wide {v v'} {q q' : Spot} : (v', q') ∈ disc r.b (v, q) →
    ∀ e, ((p v).face e q ↔ (p v').face e q')
  live_wide {v v'} {q q' : Spot} : (v', q') ∈ disc (k.w 100000) (v, q) →
    ∀ e i, ((p v).live e i q ↔ (p v').live e i q')
  mask_wide {v v' x x' ct ct'} : (v', x', ct') ∈ disc (k.w 20001) (v, x, ct) →
    ∀ e, ((p v).maskFoot e x ct ↔ (p v').maskFoot e x' ct')
  hard_wide {v v' x x' ct ct' cm cm'} :
    (v', x', ct', cm') ∈ disc (k.w 400001) (v, x, ct, cm) →
    ∀ e i, ((p v).hardFoot e i x ct cm ↔ (p v').hardFoot e i x' ct' cm')

end Snap

class SpotTheory : Prop where
  family : ∀ [Zoom] {ρ : Type} [Finite ρ] {s : Staff} {k : Key} {r : Stave.Gear}
      {m : Mill s K} {p : (ρ → K) → Snap s K},
    m.Badged k r → (∀ v, (p v).mill = m) →
    Stave.Quality r (fun v => (p v).nom) (fun v => (p v).stave) →
    Snap.SpotFamily k r p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
