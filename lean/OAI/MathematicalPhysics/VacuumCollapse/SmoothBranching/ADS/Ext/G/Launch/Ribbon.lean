module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Capsule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint

/-!
# One wave and its conjugate response

Reflecting proof (ADS chapter G). Conditions on a family of wave
profiles for launch. A ribbon calculation is local to one encounter,
on its two legs. It contains:

* the phase and complex metric amplitude of one wave per recipe;
* a soft (zero-phase) response lift supported on the outgoing leg;
* the wall particulars, including the mixed-leg term.

The lift absorbs forcing along the wall, to give data suitable for
prepayment. For instance, one may take a cut-off Taylor polynomial of
the soft response metric in a leg chart, matching through order five.
The full particulars are kept just in a small wall patch to simplify
compatibility questions across domains. This is different from the
**leg profile widths**, which the lift and waves must preserve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open Catalyst (Recipe Boll)
open scoped Matrix
open Filter
open scoped FastInstances

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

variable [Capsule]

/-! ## The wall waveform -/

namespace Capsule

def focal (J : ℝ) (R : Recipe) (x : KV 4) : K :=
  R.phase J (lam * Pulse.pitch * offset x) (aim x).1

/-- Positive-frequency potential. -/
def key (J : ℝ) (R : Recipe) (x : KV 4) : Potential KC :=
  let v := ksp (AxK.rot (yaw * t x) (ktx 0 R.v))
  let dyad := smallBump (offset x) • Matrix.vecMulVec v v
  (0, KC.wave (focal J R x) • Tint.wash dyad)

end Capsule

open Capsule

/-! ## Fields -/

abbrev Clip (A : Type) := Dial → Recipe → KV 4 → A

/-- A slow family on the badge. We only need it to lift jointly in recipe
and point (for each dial); no other conditions in the parameters. -/
structure Slow {A B : Type} [Reps A B] [Prices A] [Arcs A] (p : ℝ) (f : Clip A) : Prop where
  lifts {ξ} (hξ : Vol ξ) : LiftsOn (Function.uncurry (f ξ)) (Boll ×ˢ badge)
  hol {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {x} (hx : x ∈ badge) :
    Hol (f ξ R) (disc (s 861) x)
  price {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {x} (hx : x ∈ badge) :
    Price p (f ξ R x)

/-- Fields for a monophonic calculation at a given launching scale.
`geom`, `coat`, `cross` are amplitudes, without the phase. -/
structure Ribbon where
  phase : Bool → Band K
  geom : Bool → Band (Sq 4 KC)
  lift : Band (Sq 4 K)
  coat : Bool → Clip (Paint KC)
  cross : Clip (Paint KC)
  soft : Clip (Paint K)

namespace Ribbon

section
variable (w : Ribbon) (ξ : Dial) (R : Recipe)

/-- Single wave in the core. -/
def dg (σ : Bool) (θ : Phase) (x : KV 4) : Sq 4 KC :=
  KC.wave (w.phase σ ξ R θ x) • w.geom σ ξ R θ x

def dphase (σ : Bool) (θ : Phase) (x : KV 4) : KV 4 :=
  fun j => difZ (w.phase σ ξ R θ) x (Pi.single j 1)

/-- Single wave in the capsule. -/
def dgCapsule (σ : Bool) : KV 4 → Sq 4 KC :=
  tint (wrap σ) (w.dg ξ R σ 0)

def note (σ : Bool) (x : KV 4) : K :=
  w.phase σ ξ R 0 (disk σ x)

def leg (σ : Bool) (x : KV 4) : Paint KC :=
  KC.wave (w.note ξ R σ x) • w.coat σ ξ R x

def mixed (x : KV 4) : Paint KC :=
  KC.wave (w.note ξ R true x - w.note ξ R false x) • w.cross ξ R x

/-! ## Equations on the badge -/

def linear (σ : Bool) (x : KV 4) : Paint KC :=
  var1 (fun A => drum.wave (ink ξ) A x) (conn ξ) (w.leg ξ R σ)

def mixedWave (x : KV 4) : Paint KC :=
  let f A := drum.wave (ink ξ) A x
  var1 f (conn ξ) (w.mixed ξ R) +
    var2 f (conn ξ) (w.leg ξ R true) (Tint.bar (w.leg ξ R false))

/-- Test a quantity on connections at the soft coefficient.
This includes the quadratic conjugate correction. -/
def response {B : Type} [AddCommGroup B] [SMul K B] [Prices B]
    (f : (KV 4 → Paint K) → B) : B :=
  let h v := difZ (fun A => difZ f A v) (conn ξ) v
  difZ f (conn ξ) (w.soft ξ R) +
    ∑ σ : Bool, (h (Tint.re (w.leg ξ R σ)) + h (Tint.im (w.leg ξ R σ)))

def softWave (x : KV 4) : Paint K :=
  w.response ξ R (fun A => drum.wave (ink ξ) A x)

/-- Metric of the soft response. -/
def patch (x : KV 4) : Sq 4 K :=
  w.response ξ R (fun A => drum.fabric A x)

def einPatch (x : KV 4) : Sq 4 K :=
  let g := drum.fabric (conn ξ)
  let h v := WAction.d2B omega g v v x
  WAction.dB omega g (w.patch ξ R) x +
    ∑ σ : Bool, (h (Tint.re (w.dgCapsule ξ R σ)) + h (Tint.im (w.dgCapsule ξ R σ)))

/-! ## Conditions -/

variable (J : ℝ)

/-- Leg conditions. Here u stands for the optical label in pulse units. -/
structure Flight (σ : Bool) (θ : Phase) (x : KV 4) (u : K) : Prop where
  phase : Price (-0.65 * J) (w.phase σ ξ R θ x - mon (-J) * R.b * (lam * Pulse.pitch * u))
  null_error : Price (-0.65 * J) (w.dphase ξ R σ θ x ⬝ᵥ
    ((stone ξ θ x)⁻¹ *ᵥ w.dphase ξ R σ θ x))
  symmetric : (w.geom σ ξ R θ x).IsSymm
  off : 0.45 < |off σ true ξ θ x| → w.geom σ ξ R θ x = 0
  slice : 0.001 ≤ kZ x → w.geom σ ξ R θ x *ᵥ Tint.wash AxK.dt = 0
  ein : tint (fun v => WAction.dB kZ (stone ξ θ) v x) (w.dg ξ R σ θ) = 0

/-- The lifting term, on the outgoing leg. -/
structure Hem (θ : Phase) (x : KV 4) : Prop where
  symmetric : (w.lift ξ R θ x).IsSymm
  support : w.lift ξ R θ x ≠ 0 → |off true true ξ θ x| ≤ 0.45 ∧ High (c 176) (kZ x)

/-- Badge equations. -/
structure Show (x : KV 4) : Prop where
  coat_skew (σ) : Drum.skew (w.coat σ ξ R x) = w.coat σ ξ R x
  cross_skew : Drum.skew (w.cross ξ R x) = w.cross ξ R x
  soft_skew : Drum.skew (w.soft ξ R x) = w.soft ξ R x
  off : 0.45 < |offset x| →
    (∀ σ, w.coat σ ξ R x = 0) ∧ w.cross ξ R x = 0 ∧ w.soft ξ R x = 0
  linear (σ) : w.linear ξ R σ x = 0
  mixedWave : w.mixedWave ξ R x = 0
  softWave : w.softWave ξ R x = 0
  fit (σ) : var1 (fun A => drum.fabric A x) (conn ξ) (w.leg ξ R σ) = w.dgCapsule ξ R σ x
  einPatch : w.einPatch ξ R x = 0

/-- Compatibility on the wall. -/
structure Kiss (x : KV 4) : Prop where
  phase (σ) : w.note ξ R σ x = focal J R x
  collapse :
    Cache.traceZ (w.leg ξ R true) x + Cache.traceZ (w.leg ξ R false) x =
      (0, tint (fun f => drum.initial 0 f x) (key J R))
  collapseSoft :
    Cache.traceZ (w.soft ξ R) x + (2 : K) • Tint.re (Cache.traceZ (w.mixed ξ R) x) = 0
  lift : ∃ e : KV 4 → Sq 4 K, HolAt e x ∧ ∀ᶠ y in nhdsZ x,
    wrap true (w.lift ξ R 0) y - w.patch ξ R y = z y ^ 6 • e y

end

variable (w : Ribbon)

/-- All conditions, with the optical label lookup `label`. -/
structure Good (J C : ℝ) (label : Bool → Dial → Phase → KV 4 → K) : Prop where
  phase (σ) : Stitch σ true (-1.02 * J) (w.phase σ)
  geom (σ) : Stitch σ true (-C * J) (w.geom σ)
  lift : Stitch true true (-C * J) w.lift
  coat (σ) : Slow (-C * J) (w.coat σ)
  cross : Slow (-C * J) w.cross
  soft : Slow (-C * J) w.soft
  flight {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {σ θ x} (hx : (θ,x) ∈ rect σ true ξ) :
    w.Flight ξ R J σ θ x (label σ ξ θ x)
  hem {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {θ x} (hx : (θ,x) ∈ rect true true ξ) :
    w.Hem ξ R θ x
  show_badge {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {x} (hx : x ∈ badge) :
    w.Show ξ R x
  kiss {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {x} (hx : x ∈ badge) (he : z x = 0) :
    w.Kiss ξ R J x

end Ribbon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
