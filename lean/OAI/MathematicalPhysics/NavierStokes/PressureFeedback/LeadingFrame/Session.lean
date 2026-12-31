module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltRoute
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Stamp.Timing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DifferentiatedBounds

/-!
# Seasons, spin, and sessions

Common entry requirements for all the tilted islands (Paper III §§RP, RQ).
First check widths. Then the static spin algebra for one stroke.
Then package a whole session, a generic island. Last, help enter one
on a particular root motion.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## PaidRoute seasons

Paying for widths and length tests on the P and Q shelves.
Use full-dial aperture bounds, except in the prelude.
(`dial` here for width parameters, not stress dial settings.)
On a full dial there's a small-width regime, where the entire
beat allowance fits. On the wider windows where we have to use
the true normalized rate, either the d-axis is cheap from depth,
or we are in exposure and eligible for beacon persistence.

-/

section

open Cadence Stamp PortEnvironment MovingDomain

variable [p : Params]

/-- Tier choices. -/
def scale : StressInverse.Tier → Budget := fun t => t.which .P .P .Q

/-- Allowance on beacon length times depth. -/
def fee (t : StressInverse.Tier) := t.which (price 296) ((scale t).h^2) ((scale t).h^2)

variable [Scale]

namespace PaidRoute
variable (r : PaidRoute)

/-- Ordinary season on a full dial. -/
structure Season (b : ℝ) : Prop where
  ok : r.OK
  narrow : r.Narrow
  exposing : r.Exposing b

end PaidRoute

variable [FarApart]

namespace Seasons

variable (a : Almanac)

def route (dir : 𝓡 → Set 𝓡) : PaidRoute := ⟨scale a.tier, a.d.launch, ⟨a.d.U, dir⟩, a.deep⟩

abbrev main := route a a.d.clock.width
abbrev prelude := route a a.wide

lemma ok (r : PaidRoute) {top} (span : Almanac.Span r.R r.D top)
    (start : r.a ∈ r.D)
    (down : ∀ t, r.m.b^5 < r.R t ^ 4 → ∀ s ∈ uIcc r.a t, r.R t ≤ r.R s)
    (zero : ∀ t ∈ r.D, 0 ∈ r.S.dir t)
    (day : ∀ t ∈ r.D, ∀ w ∈ r.S.dir t, ‖w‖ ≤ 1 ∧
      ∀ z ∈ MovingDomain.slit, t + z*w ∈ r.D ∧ r.R (t + z*w) = r.R t) :
    r.OK where
  one_lt := r.m.tilt
  error := r.m.eta.1
  error_lt := r.m.eta.2
  convex := span.ord
  raw := span.op
  start := start
  diameter _ hs _ ht := um_sub (Ports.norm_hours (span.hours ht))
    (Ports.norm_hours (span.hours hs))
  one_le _ ht := (span.range ht).1
  bounded := ⟨top, fun _ ht => (span.range ht).2⟩
  deep t _ := down t
  zero := zero
  day := day

omit [FarApart] in
lemma same : (scale a.tier).b = a.b := by
  unfold Almanac.b; cases a.tier <;> rfl

lemma regular (h : a.Timed) {dir} (sub : ∀ t ∈ a.d.U, dir t ⊆ a.wide t)
    (zero : ∀ t ∈ a.d.U, 0 ∈ dir t) : (route a dir).OK := by
  refine ok _ h.span ?_ ?_ zero ?_
  · change a.d.launch ∈ a.d.U
    rw [h.launch, h.same]; exact h.era.mem
  · intro t hv
    exact h.deep _ ((same a ▸ hv))
  · intro t ht w hw
    refine ⟨(h.ink _ ht _ (sub _ ht hw)).trans ?_, h.day t ht w (sub _ ht hw)⟩
    unfold Almanac.ink; cases a.tier <;> tfast

lemma wide (h : a.Timed) : (prelude a).OK :=
  regular a h (fun _ _ => le_rfl) (fun _ ht => h.wide_zero ht)

/-! ### Exposing -/

open Ports

lemma season (h : a.Timed) (dial : a.d.dial.OK)
    (hb : a.d.dial.beacon = (scale a.tier).bulb)
    (base : 1 / a.d.dial.load * (‖(scale a.tier).bulb‖ * price 300) *
      (fee a.tier / 1) < 1) :
    (main a).Season (fee a.tier) where
  ok := regular a h (fun _ ht => h.has_width ht)
    (fun _ ht => dial.clock.zero (h.span.hours ht))
  narrow t ht w hw := by
    refine (dial.width_bound (h.span.hours ht) hw).trans ?_
    change _ ≤ (scale a.tier).capWidth
    rw [hb]; cases a.tier <;> tfast
  exposing t ht w hw := by
    have c := h.span.hours ht
    let z := ‖(scale a.tier).bulb‖ * price 300
    have cheap {M d : ℝ} (mw : ‖w‖ ≤ M) (pd : 0 < d) (low : d ≤ a.deep t)
        (b : M * z * (fee a.tier / d) < 1) :
        ‖w‖ * z * (fee a.tier / a.deep t) < 1 := by
      have f : 0 ≤ fee a.tier := by cases a.tier <;> tfast
      have hz : 0 ≤ z := mul_nonneg (norm_nonneg _) (by tfast)
      trop [b, f, mw, hz, pd, low]
    rcases Dial.mem_width.mp hw with little | ⟨k, l, r⟩
    · exact Or.inl (cheap (little.le.trans
        (div_le_div_of_nonneg_right (reach_le_one c) dial.load_pos.le))
        zero_lt_one (h.span.range ht).1 base)
    · rcases dial.sharp_cases l r with win | ⟨one, length⟩
      · left
        apply cheap (dial.width_bound c hw) (Real.exp_pos _) (h.window win)
        unfold z; rw [hb]; cases a.tier <;> tfast
      · rw [hb] at length
        exact Or.inr ⟨⟨c, .inl one⟩, length⟩

end Seasons

open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder (Day Hall)

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

abbrev via (m : Budget) (L : Launch) (R : 𝓡 → ℝ) : PaidRoute :=
  ⟨m, L.onset, ⟨L.clock.dom, L.clock.width⟩, R⟩

def tourPrelude := via .P .Proto (d₁ nodeN)
def tourDuo := via .P .Duo (d₁ nodeN)
def tourStrip := via .P .Strip (d₁ nodeStar)

variable [WindingPlacement.Interlude]

def tourK := via .Q .K (d₂ false nodeV)

end

namespace Seasons

wvariable TimeStamps

lemma tourPrelude_ok : tourPrelude.OK :=
  wide (bookE (cargoP 0)) TimeStamps.e

wvariable Playbill.Theatre

lemma duo : tourDuo.Season (price 296) :=
  season (bookE (cargoP 0)) TimeStamps.e (Playbill.Theatre.dial .Duo) rfl (by tfast)

lemma strip : tourStrip.Season (Budget.P.h^2) :=
  season (bookP (cargoP 0)) TimeStamps.p (Playbill.Theatre.dial .Strip) rfl (by tfast)

lemma k : tourK.Season (Budget.Q.h^2) :=
  season (bookK (cargoP 0)) TimeStamps.k (Playbill.Theatre.dial .K) rfl (by tfast)

end Seasons

end

/-!
## Static charge through a stroke

The material two-form is encoded by the material spin. Through a
strong stroke with unit signal in clock normalization the spin change is
exactly the d-axis of the flag. In general the signal scales this.

At the next stroke one need only test the new charge on the new
aperture plane; we can there erase any spin component parallel to
the plane.
-/

section

open Matrix

variable [Scale]

/-! ### Hat of the spin -/

lemma hat_beta (p : Pose) : DifferentialLayer.beta p = crossHat (ω p) := by
  rw [ω, crossHat_axial, transpose_mul, transpose_transpose]
  rfl

lemma spin_advance {D} {s : Stroke} {a t : 𝓡}
    {g : AsymptoticVector3} {ν : 𝓡 → AsymptoticMatrix3} {b c k}
    (ht : t ∈ D) (h : s.Tangent D a ν (fun _ => g) s.n)
    (hb : s.B ν t = crossHat b)
    (hc : crossHat c = DifferentialLayer.beta (s.child a t, s.rate a ν t)) (hk : s.k = k) :
    c = b + k ⨯₃ g := by
  subst k
  apply crossHat_injective
  rw [hc, h.beta_child ht, hb]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [add_mulVec, Stroke.wedge_mulVec, crossHat_mulVec, crossHat_mulVec,
    LinearMap.map_add₂]

/-! ### Aperture plane -/

lemma tangent_same {k a b : AsymptoticVector3} (hk : k ≠ 0)
    (dot : k ⬝ᵥ a = k ⬝ᵥ b)
    {u v} (hu : k ⬝ᵥ u = 0) (hv : k ⬝ᵥ v = 0) :
    u ⬝ᵥ (crossHat a *ᵥ v) = u ⬝ᵥ (crossHat b *ᵥ v) := by
  rw [crossHat_mulVec, crossHat_mulVec, ← sub_eq_zero, ← dotProduct_sub,
    ← LinearMap.sub_apply, ← map_sub]
  exact triple_tangent _ _ _ _ hk hu (by rw [dotProduct_sub, dot, sub_self]) hv

lemma Pitch.strong_ne {f : GramTriple} {c : 𝓡} (hc : c ≠ 0)
    {k} (p : Pitch f k 0 c) :
    k ≠ 0 := by
  intro hz
  exact hc (p.y.symm.trans (by rw [hz, zero_dotProduct]))

/-! ### Axial launch -/

lemma cross_up (x : AsymptoticVector3) (t : 𝓡) : (x ⨯₃ (t • asymptoticUnitVec 2)) 2 = 0 := by
  simp [cross_apply, asymptoticUnitVec]

namespace Guise

variable {b c : ℝ} {α : 𝓡} {f : GramTriple} (h : Guise b c α f)
    {k : AsymptoticVector3} {r : 𝓡} (p : Pitch f k 0 r)
include h p

lemma amp (v : 𝓡) : Stroke.amp f k (v • asymptoticUnitVec 2) = α * r * v := by
  rw [Stroke.amp, smul_dotProduct, asymptoticUnitVec_dotProduct,
    h.tilt, p.y, smul_eq_mul, mul_assoc, mul_comm]

variable (hr : r ≠ 0)
include hr

lemma axis (v : 𝓡) : Stroke.Axis f k (v • asymptoticUnitVec 2) where
  valid := h.valid
  nonzero := p.strong_ne hr
  kx := p.x
  kd := p.d
  gd := by rw [smul_dotProduct, asymptoticUnitVec_dotProduct, h.d, smul_zero]

omit p hr in
lemma cross {g σ} (axis : Stroke.Axis f k g) (amp : Stroke.amp f k g = σ) :
    k ⨯₃ g = σ • f.d := by
  rw [axis.cross, h.angle, amp, neg_one_mul, neg_neg]

end Guise

end

/-!
## Leading-geometry sessions

Common to all the P and Q tilted islands. Paper III §§RP / RQ.

* A session is static data for a chamber, an assigned schedule
  and a rig, and motion of the **root** before any of the slots.
* `OK` is all the requirements of the data to begin. With
  `Playing`, we can continue all the way through the slots.

Additional lighting requirements will only come up in Q.
-/

open ApertureScript NonlinearStack MovingDomain

/-! ### Slot assignment -/

section

variable {J : ℕ}

def opening : Bool → Cue
  | true => .one
  | false => .clock

lemma opening_use (r : Bool) : (opening r).Use r := by cases r <;> simp [opening]

lemma opening_flex (r : Bool) : (before (opening r)).flex = True := by cases r <;> rfl

/-- Consecutive slots, using both clearances if rinsing. -/
structure OrderOfPlay (r : Bool) (slot : Cue → Slot J) (start : NonlinearStack.Node J) : Prop where
  open_eq : start = (slot (opening r)).castSucc
  one : r → (slot .one).succ = (slot .two).castSucc
  two : r → (slot .two).succ = (slot .clock).castSucc
  clock : (slot .clock).succ = (slot .probe).castSucc

namespace OrderOfPlay

variable {r : Bool} {f : Cue → Slot J} {a : NonlinearStack.Node J} (o : OrderOfPlay r f a)
include o

lemma through (P : Age → NonlinearStack.Node J → Prop)
    (init : P (before (opening r)) a)
    (step : ∀ q : Cue, q.Use r → P (before q) (f q).castSucc → P (afterCue q) (f q).succ)
    (q : Cue) (h : q.Use r) :
    P (before q) (f q).castSucc := by
  rw [o.open_eq] at init
  have one (rinsing : r = true) : P (.one) (f .one).castSucc := by
    rw [rinsing] at init
    exact init
  have two (rinsing : r = true) : P (.two) (f .two).castSucc :=
    (o.one rinsing) ▸ step .one rinsing (one rinsing)
  have clock : P (.clock) (f .clock).castSucc := by
    cases r
    · exact init
    · exact (o.two rfl) ▸ step .two rfl (two rfl)
  cases q
  · exact one h
  · exact two h
  · exact clock
  · exact o.clock ▸ step .clock trivial clock

variable {q : Cue}

lemma lo (h : q.Use r) : a ≤ (f q).castSucc :=
  o.through (fun _ i => a ≤ i) le_rfl (fun _ _ ih => ih.trans Fin.castSucc_lt_succ.le) q h

lemma lt (h : q.Use r) (ne : q ≠ .probe) :
    (f q).succ < (f .probe).succ := by
  have c : (f .clock).succ < (f .probe).succ :=
    o.clock.trans_lt Fin.castSucc_lt_succ
  have t (rinse : r = true) : (f .two).succ < (f .probe).succ :=
    (o.two rinse).trans_lt (Fin.castSucc_lt_succ.trans c)
  cases q
  · exact (o.one h).trans_lt (Fin.castSucc_lt_succ.trans (t h))
  · exact t h
  · exact c
  · exact (ne rfl).elim

lemma hi (h : q.Use r) : (f q).succ ≤ (f .probe).succ :=
  if e : q = .probe then by rw [e] else (o.lt h e).le

lemma covers {i : Slot J} (lo : a ≤ i.castSucc)
    (hi : i.succ ≤ (f .probe).succ) : ∃ q : Cue, q.Use r ∧ f q = i := by
  by_contra no
  have step (q : Cue) (hq : q.Use r) (ih : (f q).castSucc ≤ i.castSucc) :
      (f q).succ ≤ i.castSucc :=
    Nat.succ_le_of_lt ((show f q ≤ i from ih).lt_of_ne (fun e => no ⟨q, hq, e⟩))
  have here := o.through (fun _ k => k ≤ i.castSucc) lo step .probe trivial
  exact Fin.castSucc_lt_succ.not_ge (hi.trans (step .probe trivial here))

end OrderOfPlay
end

/-! ### Session setup -/

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J n : ℕ} {w : World I}

structure Session (w : World I) (J n : ℕ) where
  -- Chamber
  ch : Chamber w J
  b : Banner I J
  pantry : Pantry w
  /-- Optional symmetric correction from relative rates.
  Present in Q, not in P. -/
  correction : Option (SymbolAlgebra.Pt I → AsymptoticMatrix3)
  fee : ℝ
  tax : ℝ
  -- Budgets
  m : Budget
  widths : 𝓡 → Set 𝓡
  depth : 𝓡 → ℝ
  vertical : ℝ
  -- Island
  rig : RegistrationParameters n
  slot : Cue → Slot J
  ear : Ear I n
  /-- For clearance registration: incoming spin if rinsing. -/
  spin : Venue I → AsymptoticVector3
  root : Venue I → Path

namespace Session

variable (s : Session w J n)

abbrev route : PaidRoute := ⟨s.m, w.start, ⟨w.U, s.widths⟩, s.depth⟩

abbrev rinse := s.rig.score.rinse
abbrev Uses := s.rig.Uses
abbrev first := opening s.rinse
abbrev last := (s.slot .probe).succ
abbrev src (q) := (s.slot q).castSucc
abbrev dst (q) := (s.slot q).succ
abbrev bo := s.ch.booth ∘ s.slot
abbrev Active (q) := s.b.Active (s.slot q)
abbrev signal := s.rig.signal s.bo

abbrev T := s.correction.getD 0

/-- Poses from a frame. In P these are the frame evaluations. -/
def take (F : DifferentialLayer.Defo w.Sym) (z : Venue I) : Path := fun t =>
  let p := w.pathF z F t
  (p.1, s.correction.elim p.2 fun c => p.2 + c (t,z) * p.1)

def Charged (z : Venue I) : Prop :=
  ∃ v, Static w.U (s.root z) v ∧ v 2 = 0 ∧
    (s.rinse → v = s.spin z) ∧
    (s.rinse = false → z.1 ∈ s.rig.shore → v = 0)

variable [Params]

abbrev Nearby (z z') := s.route.NearAt .one (s.root z) (s.root z')

/-- Permitted site pair; includes activation-comparison and
price-comparison tests. -/
structure Match (z z' : Venue I) : Prop where
  left : z ∈ s.b.S
  right : z' ∈ s.b.S
  cap : ‖s.b.cap (z'-z)‖ < 1
  wind : ‖z'.1 2 - z.1 2‖ < s.vertical
  low : ∀ t ∈ w.U, s.depth t ≤ s.m.b ^ 100 → s.Nearby z z' t

/-- Test at a particular time. A coarse comparison is allowed
(for the jumping vertical caps in Q) but only at great depth. -/
def Now (z z' : Venue I) (t : 𝓡) :=
  s.Nearby z z' t ∨ s.route.High t ∧ Tracks (s.root z t) (s.root z' t)

/-- Entrance checks for a session (enough for entrance at clock in Proto). -/
structure OK : Prop where
  order : OrderOfPlay s.rinse s.slot s.ch.start
  ticket : s.ch.Ticket s.b s.fee s.tax s.last
  heading : s.b.Heading s.pantry
  nonneg : 0 ≤ s.fee
  small : Real.exp (-10 * s.tax) ≤ s.m.e
  widths : s.widths = s.pantry.ledger.clock.width
  route : s.route.OK
  welcome {z} : z ∈ s.b.S → s.route.Welcome (s.root z)
  base {z} : z ∈ s.b.S → EqOn (s.take s.ch.base z) (s.root z) w.U
  charged {z} : z ∈ s.b.S → s.Charged z
  petite {z t} : z ∈ s.b.S → t ∈ w.U →
    ∀ v ∈ (Ledger.pet s.pantry.ledger) t, s.Match z (z+v) ∧ s.Now z (z+v) t
  source : s.rig.source = s.m.source
  costumes : s.rig.Costumes s.b s.m.b s.m.h
  grip : s.rig.Grip s.b s.bo s.spin s.ear s.vertical

/-- Also calibrated to continue through the slots. -/
structure Playing : Prop extends s.OK where
  narrow : s.route.Narrow
  sound {z} : z ∈ s.b.S → s.route.Sound s.rig z.1 (s.root z)

section
variable (x : Rack I J)

abbrev path (i) := s.take (s.ch.frame x i)
abbrev entry (q) := s.path x (s.src q)
abbrev exitPath (q) := s.path x (s.dst q)
abbrev stroke (q) := s.ch.stroke x (s.slot q)
abbrev Walk := s.ch.Walk s.b s.pantry s.T x

end

namespace OK

variable {s} (h : s.OK) {q : Cue} {z : Venue I}
include h

lemma fits : s.b.Fits w := h.heading.fits

lemma point (hz : z ∈ s.b.S) {t} (ht : t ∈ w.U) : (t,z) ∈ w.S :=
  ⟨ht, (h.fits.start_mem hz).2⟩

lemma world (hz : z ∈ s.b.S) : z.1 ∈ w.W := by
  rw [h.fits.W]; exact hz.1

lemma initial (x) (hz : z ∈ s.b.S) :
    EqOn (s.path x s.ch.start z) (s.root z) w.U := by
  have e : s.ch.frame x s.ch.start = s.ch.base := s.ch.isle.ref_start _
  rw [path, e]
  exact h.base hz

lemma clock_entry (dry : s.rinse = false) (x) (hz : z ∈ s.b.S) :
    EqOn (s.entry x .clock z) (s.root z) w.U := by
  have e := h.order.open_eq
  rw [dry] at e
  change _ = s.src .clock at e
  rw [entry, ← e]
  exact h.initial x hz

lemma valid (u : s.Uses q) : (s.bo q).Valid s.b (s.slot q) :=
  h.ticket.valid _ (h.order.lo u) (h.order.hi u)

lemma price (u : s.Uses q) : (s.bo q).Price s.b s.fee s.fee s.tax :=
  h.ticket.price _ (h.order.lo u) (h.order.hi u)

lemma strong (u : s.Uses q) (ne : q ≠ .probe) (v) :
    (s.bo q).reed.turn v = 1 := by
  have e : (s.bo q).reed.weak = false := h.ticket.terminal _ (h.order.lo u) (h.order.lt u ne)
  rw [Reed.turn, e]; rfl

lemma onAir (u : s.Uses q) :
    RegistrationParameters.onAir s.b s.bo q z ↔ s.Active q z := by
  rw [RegistrationParameters.onAir, (h.valid u).slot]

lemma here (hz : z ∈ s.b.S) : s.rig.Here s.b s.bo s.spin s.ear z := h.grip.here hz

lemma quiet (u : s.Uses q) (hz : z ∈ s.b.S) (off : ¬s.Active q z) :
    (s.bo q).dv z = 0 :=
  (h.here hz).quiet _ u (off ∘ (h.onAir u).mp)

lemma mask (u : s.Uses q) (hz : z ∈ s.b.S) (on : s.Active q z) :
    (s.bo q).mask z ≠ 0 :=
  ((h.valid u).shield hz on).trans_ne one_ne_zero

lemma tag_of_mask (u : s.Uses q) (hz : z ∈ s.b.S) (m : (s.bo q).mask z ≠ 0) :
    ∃ t, t.cue = q ∧ s.ear z t :=
  (h.here hz).hears _ u ((h.valid u).onMask hz m)

lemma tag (u : s.Uses q) (hz : z ∈ s.b.S) (on : s.Active q z) :
    ∃ t, t.cue = q ∧ s.ear z t := h.tag_of_mask u hz (h.mask u hz on)

lemma live (u : s.Uses q) (hz : z ∈ s.b.S) (on : s.Active q z) :
    (s.bo q).k z ≠ 0 :=
  (h.valid u).onBuffer hz ((h.valid u).onMask hz (h.mask u hz on))

variable {t : Tag n}

lemma use (hz : z ∈ s.b.S) (ear : s.ear z t) : s.Uses t.cue := (h.here hz).used ear

lemma guise (hz : z ∈ s.b.S) (ear : s.ear z t) :
    Guise s.m.b s.m.h s.rig.score.α (s.rig.chart t z.1) :=
  h.costumes.guises _ hz.1 _ (h.use hz ear)

lemma k_strong (hz : z ∈ s.b.S) (ear : s.ear z t) (ne : t.cue ≠ .probe) :
    (s.bo t.cue).k z = s.rig.factor • (s.rig.chart t z.1).ky := by
  rw [(h.here hz).k ear]
  cases t
  · rfl
  · rfl
  · rfl
  · exact (ne rfl).elim

lemma pitch (hz : z ∈ s.b.S) (ear : s.ear z t) (ne : t.cue ≠ .probe) :
    Pitch (s.rig.chart t z.1) ((s.bo t.cue).k z) 0 s.rig.factor := by
  rw [h.k_strong hz ear ne]
  exact strong_pitch (h.guise hz ear).valid _

lemma probe {i a j} (hz : z ∈ s.b.S) (ear : s.ear z (.probe i a j)) :
    (s.bo .probe).k z = RegistrationParameters.probeK (s.rig.score.mesh.slope j) (s.rig.lane i z.1) :=
  (h.here hz).k ear

lemma pitch_probe {i a j} (hz : z ∈ s.b.S) (ear : s.ear z (.probe i a j)) :
    Pitch (s.rig.lane i z.1) ((s.bo .probe).k z) 1 (s.rig.score.mesh.slope j) := by
  rw [h.probe hz ear]
  exact probe_pitch (h.guise hz ear).valid _

lemma tuned (t : Tag n) : ∃ x y, ∀ z ∈ s.b.S, s.ear z t →
    Pitch (s.rig.chart t z.1) ((s.bo t.cue).k z) x y := by
  by_cases e : t.cue = .probe
  · cases t <;> cases e
    exact ⟨_, _, fun _ => h.pitch_probe⟩
  · exact ⟨_, _, fun _ hz ear => h.pitch hz ear e⟩

end OK

end Session

/-!
## Beginning a session

Transfer the root receipts and neighbor estimates.
-/

/-- A petite shift stays in the banner and inside its cap,
by homogeneity and the heading condition on the closed ball. -/
theorem forward {b : Banner I J} {l : Pantry w} (h : b.Heading l)
    {z} (hz : z ∈ b.S) {t} (ht : t ∈ w.U) {v} (hv : v ∈ (Ledger.pet l.ledger) t) :
    z + v ∈ b.S ∧ ‖b.cap (z+v-z)‖ < 1 ∧ z+v-z ∈ (Ledger.pet l.ledger) t := by
  have ok := h.pantry.epoch.ok
  have here : (t,z) ∈ l.ledger.dom :=
    h.pantry.dom.symm ▸ ⟨ht, (h.fits.start_mem hz).2⟩
  obtain ⟨c, hc, hm⟩ := MovingDomain.cap_dilates (ok.linear (ok.time here)) _ hv
  change ‖l.ledger.cap t (c • v)‖ < 1 at hm
  have fee := h.cap t ht _ hm.le
  rw [b.cap_linear.map_smul, norm_smul] at fee
  have e : ‖b.cap v‖ < 1 :=
    (mul_lt_mul_iff_right₀ (zero_lt_one.trans hc)).mp
      (by rw [mul_one]; exact fee.trans_lt hc)
  rw [add_sub_cancel_left]
  exact ⟨⟨h.ok.w_add hz.1 ((norm_fst_le _).trans_lt e), trivial⟩, e, hv⟩

variable [Params]

lemma Session.friends (s : Session w J n) {t z z'} (ht : t ∈ w.U)
    (l : z ∈ s.b.S) (r : z' ∈ s.b.S)
    (cap : ‖s.b.cap (z'-z)‖ < 1)
    (wind : ‖z'.1 2 - z.1 2‖ < s.vertical)
    (all : ∀ u ∈ w.U, s.Nearby z z' u) :
    s.Match z z' ∧ s.Nearby z z' t :=
  ⟨⟨l, r, cap, wind, fun u hu _ => all u hu⟩, all t ht⟩

lemma Session.invite {s : Session w J n} {t z z'}
    (friend : s.Match z z' ∧ s.Nearby z z' t) :
    s.Match z z' ∧ s.Now z z' t := ⟨friend.1, .inl friend.2⟩

namespace PaidRoute

variable {r : PaidRoute} {p : Path}
variable [FarApart]

lemma welcome (h : r.Narrow) (g : Receipt r.m.source r.S r.R p) : r.Welcome p := by
  refine ⟨_, _, g, by cases r.m <;> tfast, by cases r.m <;> tfast,
    by cases r.m <;> tfast, ?_⟩
  intro t ht w hw
  refine le_trans ?_ r.m.allowance
  refine mul_le_mul_of_nonneg (h _ ht _ hw) ?_ (norm_nonneg _) ?_
  · cases r.m <;> tfast
  exact zero_le_one.trans r.m.one_le

end PaidRoute

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
