module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era.Receive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Spectacle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Stamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTreaty
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Clearing the earlier booths

* Warm probe geometry in the side regime
* The two earlier booths and checks
* The short chords for the earlier passes
* Fly window compatibility
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped XPay

/-!
## Warm probe geometry in the side regime

* Position-only paths (`Loft`) for warm watching.
  At these positions we can test the geometry even with
  completely arbitrary sky history; see `Look.sky`.
  We'll use this in particular on spiked histories as in
  `Receive`.
* Long pings give `Reach` in this regime (transport of
  warm trips by ruling moves). The warm width margin accommodates
  relative resolution in depth thanks also to our floor. This also
  pays for window and relative movement conditions.
* A foundation for the booths (main and side), coming with
  a venue agreeing with the annular metric on a halo. We check
  the consequences of venue health and pose guarantees
  in both regimes.

-/

section

open ZoomCalc Geo Geo.Echo G.Wx Relay

variable [Request] [Design] [Forecast] [Zoom]
variable {i : G.Issue}

/-- Warm pocket paths. The witnessing sky need not be the one used in a run. -/
def Loft (i : G.Issue) (p : K → K4) : Prop :=
  ∃ s ∈ days i, ∃ a, Probe i.ann s a p

namespace Loft

private theorem floor (y : Slip) :
    let f := 2e-20 * y.nextDial.Ldiam
    0 < f ∧ Low (2 * y.nextDialPrices.δ) f := by
  exact ⟨mul_pos (by norm_num) y.nextScale.Ldiam_pos, by
    have t := (ExactPrice.real (by norm_num : (2e-20 : ℝ) ≠ 0)).low.mul y.nextScale.Ldiam.low
    norm_num at t ⊢
    simpa only [map_ofNat, one_div] using t⟩

variable {s : G.Wx.Scope}

theorem volume {x} (hx : x ∈ field i.y) :
    2 * |x| ≤ 10 * i.y.nextDial.Hdiam := by
  have hz : Fuzzy _ _ := hx
  linarith only [hz.two_mul (mul_nonneg (by norm_num) i.y.nextScale.Hdiam_pos.le)]

private theorem level {x} (hx : x ∈ field i.y) :
    Fuzzy |x| (10 * i.y.nextDial.Hdiam) :=
  .of_le (le_trans (by linarith only [abs_nonneg x]) (volume hx))

private theorem plan [G.Fares] (ci : i.Credible) (hs : s ∈ days i) : Plan i.y i.ann s :=
  G.Fares.warm_plan ⟨_, by xpay i.y.pos [], ci.regular⟩
    (G.Fares.safe_floor i.y (floor i.y).1 (floor i.y).2) hs

theorem pathways [G.Fares] (ci : i.Credible) : Pathways i where
  plan := plan ci
  cover {x} hx := by
    obtain ⟨u, safe, rfl⟩ := PoseSafe.halo_pocket ci (level hx.1)
    refine ⟨_, warmRate_mem i.y _ (u 2), u, ⟨?_, le_rfl⟩, rfl⟩
    have e : i.h.level (i.ann.pocketChart u) = u 2 :=
      Cove.level ci.regular (safe.1.band ci zero_mem_delta)
    rwa [← e]

theorem still [G.Fares] (ci : i.Credible) {x} (hx : x ∈ bedrock i) :
    ∃ p, Loft i (fun _ => p) ∧ i.ann.pocketChart p = x := by
  obtain ⟨s, hs, p, hp, rfl⟩ := (pathways ci).cover hx
  exact ⟨_, ⟨s, hs, _, (Fair.const 0).probe_const hp⟩, rfl⟩

theorem safe [G.Fares] {p} (h : Loft i p) (ci : i.Credible) : PoseSafe i.y p := by
  obtain ⟨_, hs, _, pr⟩ := h
  exact ⟨(plan ci hs).pose pr, level ((plan ci hs).field pr.zone)⟩

/-- Slack for relative resolution. -/
theorem budget (i : G.Issue) :
    0 < extra i.y ∧ extra i.y ≤ 0.76 * i.y.nextDialPrices.W := by
  simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
  xpay i.y.pos []

/-- Scope at a pocket point. -/
structure Room (i : G.Issue) (s : G.Wx.Scope) (p : K4) : Prop where
  zone : p ∈ s.zone
  plan : Plan i.y i.ann s
  positive : 0 ≤ kappa i.y (p 2)
  low : Low (kappa i.y (p 2)) (p 2)

variable {p : K4}

theorem room [G.Fares] (ci : i.Credible) (hs : s ∈ days i) (hp : p ∈ s.zone) :
    Room i s p := by
  have m := plan ci hs
  refine ⟨hp, m, ?_, ?_⟩
  · have safe := PoseSafe.const (u := p) (level (m.field hp))
    exact i.y.nextLadder.W_pos.le.trans safe.1.bounds.1
  · rcases (kappa_le i.y (p 2)).eq_or_lt with e|l
    · rw [e]
      obtain ⟨_, _, rfl⟩ := hs
      exact Fuzzy.low hp.1.2 (floor i.y).1.le (floor i.y).2
    exact low_kappa i.y l

namespace Room
variable (h : Room i s p)
include h

private theorem legit : Legit i.y s.toGauge (p 2) := h.plan.legit h.zone

theorem stack :
    extra i.y ≤ s.time ∧ s.time + extra i.y ≤ s.ang ∧
    s.ang ≤ s.width p 2 ∧ kappa i.y (p 2) + extra i.y ≤ s.width p 2 := by
  have e : s.width p 2 = s.ang + kappa i.y (p 2) / 2 :=
    congrArg (fun f => s.ang + f (p 2)) h.plan.radial
  rw [e]
  exact ⟨(budget i).2.trans h.legit.lower, h.legit.width,
    by linarith only [h.positive], by linarith only [h.legit.kappa]⟩

theorem width (j) : extra i.y ≤ s.width p j := by
  obtain ⟨t, a, x, _⟩ := h.stack
  have v : extra i.y ≤ s.ang := by linarith only [t, a, (budget i).1]
  fin_cases j
  exacts [t, t, v.trans x, v]

theorem level_near {q} (hq : q ∈ disc (s.width p 2) (p 2)) :
    Low (kappa i.y (p 2)) q ∧ q ∈ field i.y := by
  have v := h.stack.2.2.2
  have hi : High (kappa i.y (p 2)) (q - p 2) :=
    High.mono hq (by linarith only [v, (budget i).1])
  constructor
  · simpa using h.low.add hi
  · let p' := Function.update p 2 q
    have m : p' ∈ box (s.width p) p := by
      intro j
      by_cases e : j = 2
      · subst j; simpa [p']
      simp [p', e]
    simpa [p'] using h.plan.field (h.plan.stay h.zone m)

theorem relative {v} (hv : v ∈ box (s.width p) p) (a) :
    High (extra i.y) ((v 2 - p 2) / max |p 2| a) := by
  have d : Low (kappa i.y (p 2)) (max |p 2| a) :=
    h.low.of_abs_le ((le_max_left ..).trans (le_abs_self _))
  exact (High.div (hv 2) d).mono (by linarith only [h.stack.2.2.2])

end Room

abbrev stool (s : G.Wx.Scope) (p : K4) : Stool :=
  ⟨p 2, p 3, s.time, s.width p 2, s.ang⟩

open E.Engine

theorem Room.window (ci : i.Credible) (r : Room i s p)
    {ζ} (fee : ζ ≤ extra i.y) {g : Air → K4 → KMat 4 4}
    (h : ∀ a x, halo i x → g a x = i.ann.gCart x) (w) :
    Fly.Window i.ann w g ζ (stool s p) where
  pocket _ ht :=
    (PoseSafe.const (level (r.level_near ht.1).2)).1.band ci zero_mem_delta
  quiet ht x hx a := h a x (.of_le (hx.trans (volume (r.level_near ht.1).2)))
  angle := fee.trans (r.width 3)
  depth ht _ _ := (r.level_near ht.1).1.mono (by
    change _ ≤ s.width p 2 - ζ
    linarith only [fee, r.stack.2.2.2])

variable {A : K → Air} {q : K → K4}

private theorem rows (pr : Probe i.ann s A q) :
    Set.MapsTo q delta (stool s (q 0)).rows :=
  fun _ ht => ⟨pr.move ht 2, pr.move ht 3⟩

variable {ζ H : ℝ} {m : Ping} {E : Move Air}

private theorem child (hs : s ∈ days i) (r : Room i s (q 0)) (pr : Probe i.ann s A q)
    (fee : ζ ≤ extra i.y) {leg check}
    (h : m.Long i.ann.pocketChart (stool s (q 0)) ζ H leg check E)
    {b} (near : m.Near (stool s (q 0)) ζ H b) :
    Probe i.ann s A (fun t => m.child (q t) b) := by
  have row0 := rows pr zero_mem_delta
  have x := h.x row0 near
  refine ⟨pr.fair, ?_, ?_, ?_⟩
  · exact (h.child_hol near).arc (pr.arc.pair (.const b)) (fun _ ht => ⟨rows pr ht, mem_disc_self⟩)
  · obtain ⟨_, _, rfl⟩ := hs
    simp only [warmScope, scope, Set.mem_ofPred_eq, x]
    exact pr.zone
  · intro t ht
    have rowt := rows pr ht
    have u : High s.ang (q t 2 - q 0 2) := (pr.move ht 2).mono r.stack.2.2.1
    have d := h.variation row0 rowt near u (pr.move ht 3)
    have time j (hj : s.width (q 0) j = s.time) :
        High s.time (m.child (q t) b j - m.child (q 0) b j) := by
      have g := (d.apply j).mono (show s.time ≤ _ by linarith only [r.stack.2.1, fee])
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm] at g
      simpa only [sub_add_cancel] using g.add ((pr.move ht j).mono hj.ge)

    rw [show s.width (m.child (q 0) b) = s.width (q 0) by simp [Scope.width, x]]
    intro j
    change High _ (m.child (q t) b j - m.child (q 0) b j)
    fin_cases j
    · exact time _ rfl
    · exact time _ rfl
    · change High _ (m.child (q t) b 2 - m.child (q 0) b 2)
      rw [h.x rowt near, x]
      exact pr.move ht 2
    · change High _ (m.child (q t) b 3 - m.child (q 0) b 3)
      rw [h.y rowt near, h.y row0 near, add_sub_add_right_eq_sub]
      exact pr.move ht 3

theorem reach [G.Fares] [FlowTheory] (ci : i.Credible) (fee : ζ ≤ extra i.y)
    {w g leg check} (quiet : ∀ (a : Air) x, halo i x → g a x = i.ann.gCart x)
    (fly : ∀ p, Fly.Window i.ann w g ζ p → Long i.ann.pocketChart p ζ H leg check E) :
    Reach i E := by
  rintro s hs A x ⟨q, pr, e⟩ f hf test a
  have r := room ci hs pr.zone
  obtain ⟨_, m⟩ := fly _ (r.window ci fee quiet w)
  refine ((FlowTheory.mobile m.toSpec).arc a pr.arc (rows pr) hf ?_).congr
    (fun _ ht => congrArg _ (e ht).symm)
  rintro b ⟨_, ht, hb⟩
  exact test _ (child hs r pr fee m ⟨_, rows pr ht, _, mem_disc_self, hb⟩).trip

end Loft

/-! ### Common sky tests -/

namespace Look
open Silo Silo.Tabs

def routes (i : G.Issue) : Look → (K → K4) → Prop
  | .main _ => PoseSafe i.y
  | .side => Loft i

variable (k : Look)

abbrev sky (i : G.Issue) :=
  SkyTest.climate (fun u => i.ann.pocketChart ∘ u) (k.routes i) (k.floor i.y)

theorem safe [G.Fares] (ci : i.Credible) {p} (hp : k.routes i p) : PoseSafe i.y p := by
  cases k
  · exact hp
  · exact Loft.safe hp ci

theorem audible {f} (h : Air (side.sky i) f) : Audible i f := by
  rintro s hs u _ ⟨p, pr, e⟩ k'
  have hL : side.routes i p := ⟨s, hs, u, pr⟩
  exact (SkyTest.heard h hL (fun t => shift (u t) (k' t))).congr
    (fun _ ht => congrArg (fun z => f () (_, z)) (e ht).symm)

/-- Any sufficiently small spatial translation takes routes to routes
(position mapped while the sky is free). -/
theorem move [G.Fares] [ArcTheory] (ci : i.Credible)
    {p} (hp : k.routes i p) {d} (hd : High (tiny i.y) d) :
    ∃ p', k.routes i p' ∧ Set.EqOn (i.ann.pocketChart ∘ p')
      (fun t => i.ann.pocketChart (p t) + d) delta := by
  have a := ((k.safe ci hp).1.cart ci).add (.const d)
  cases k with
  | main =>
    obtain ⟨p', h', e, _⟩ := PoseSafe.perturb hp ci
      (show _ ≤ tiny i.y by unfold tiny; linarith only [i.y.nextLadder.δ_pos])
      a (by simp [hd])
    exact ⟨p', h', e⟩
  | side =>
    obtain ⟨s, hs, u, pr⟩ := hp
    have v := ((Loft.pathways ci).plan hs).visits pr.trip
    obtain ⟨p', h', e⟩ := v.nudge v.fair.arc a (by
      intro t _
      rw [mem_disc, Prod.mk_sub_mk, sub_self]
      refine High.pair .zero ?_
      simpa using hd)
    exact ⟨p', ⟨s, hs, u, h'⟩, e.symm⟩

/-- Snapshot positions touched by routes. -/
def touches (i : G.Issue) (x) :=
  ∃ p, k.routes i p ∧ i.ann.pocketChart (p 0) = x

theorem halo_of_touch [G.Fares] (ci : i.Credible) {x} (h : k.touches i x) : halo i x := by
  obtain ⟨_, hp, rfl⟩ := h
  exact (k.safe ci hp).in_halo ci zero_mem_delta

theorem touch_volume [G.Fares] (ci : i.Credible) {x} (h : side.touches i x) :
    2 * |i.h.level x| ≤ 10 * i.y.nextDial.Hdiam := by
  obtain ⟨p, ⟨_, hs, _, q⟩, rfl⟩ := h
  have r := (Loft.pathways ci).plan hs
  have e : i.h.level (i.ann.pocketChart (p 0)) = p 0 2 := Cove.level ci.regular (r.band q.zone)
  rw [e]
  exact Loft.volume (r.field q.zone)

theorem side_touches [G.Fares] (ci : i.Credible) {x} (hx : x ∈ bedrock i) :
    side.touches i x := by
  obtain ⟨_, hp, rfl⟩ := Loft.still ci hx
  exact ⟨_, hp, rfl⟩

theorem touching [G.Fares] [ArcTheory] (ci : i.Credible) {x y}
    (h : k.touches i x) (d : High (tiny i.y) (y - x)) : k.touches i y := by
  obtain ⟨_, hp, rfl⟩ := h
  obtain ⟨_, hv, e⟩ := k.move ci hp d
  exact ⟨_, hv, (e zero_mem_delta).trans (add_sub_cancel ..)⟩

end Look

/-! ### Venue -/

open Silo T.Glide

variable [Block] [Widget] [Relay.Press] [T.Disk.Engine]
variable {n : Brochure}

abbrev floorplan (n : Brochure) (a) := (stageISO n a).lobby.base

structure Foundation (i : G.Issue) (n : Brochure) : Prop where
  steps : Scales i.y n.slip
  issue : i.Credible
  hall : n.hall = i.h
  lambda : Price 0 n.hall.lam
  wide : UniformZ (i.y.x * c 98) (Function.uncurry (floorplan n))
  healthy (a x) : Healthy (floorplan n a x)
  quiet (a x) : halo i x → floorplan n a x = i.ann.gCart x

namespace Foundation
variable (h : Foundation i n)
include h

theorem pose [ArcTheory] {p} (hp : PoseSafe i.y p) (a : K → Sky) :
    Arc (fun t => floorplan n (a t) (i.ann.pocketChart (p t))) := by
  have r := h.issue.regular
  have b := PoseLegit.cost_bill i
  have metric := r.cart_reg.comp_shift (Spring.chart r)
    (fun x hx => by
      change i.ann.Wide (i.ann.pitch (i.ann.chart (i.ann.pocket x)))
      rw [r.pitch_chart hx]
      exact hx) (by linarith only [b]) b.1
  have move := (metric.hol (p 0) (hp.1.band h.issue zero_mem_delta)).arc hp.1.arc
    (fun _ ht => (hp.1.high ht).mono (by linarith only [b]))
  exact move.congr fun _ ht => (h.quiet _ _ (hp.in_halo h.issue ht)).symm

theorem day : Day i :=
  ⟨h.issue, fun x hx => by
    rw [← h.quiet 0 x hx]; exact (h.healthy _ _).price⟩

theorem venue_width : UniformZ (i.y.x * c 98) (Function.uncurry (venue n)) :=
  .matrix (fun j k => (h.wide.entry j k).ofK)

theorem background (a x) : Logic.Background 0 (venue n a x) := by
  have v := h.healthy a x
  have d : (venue n a x).det = ((floorplan n a x).det : KC) :=
    ((algebraMap K KC).map_det _).symm
  exact ⟨v.symm.map _, fun j k => by simpa using (v.price.entry j k).ofK,
    by rw [d]; simpa using v.det_neg,
    by rw [d]; simpa using v.det_low⟩

variable [ArcTheory] [G.Fares] (k : Look)

theorem cue (j l) :
    Tabs.Cue (k.sky i) (fun z => venue n z.1 z.2 j l) :=
  SkyTest.mk ((h.venue_width.entry _ _).mono'
    ((k.venue _).trans (by unfold Look.floor; linarith only [k.charge_pos i.y])))
    (fun _ hp _ => ((h.pose (k.safe h.issue hp) _).entry _ _).ofK)

open Silo.Tabs
variable [HullTheory]

private theorem det : Cue (k.sky i) (fun z => (venue n z.1 z.2).det) := by
  have v : Weather.Valid (k.sky i) := SkyTest.valid
  have t : Kitchen (Air (k.sky i)) :=
    ⟨SkyTest.stable (fun _ hp => (k.safe h.issue hp).1.cart h.issue), v.const 1, v.mul⟩
  exact t.det (m := fun _ z => venue n z.1 z.2) (h.cue k)

omit h [ArcTheory] [G.Fares] [HullTheory] [Block] [Widget] [Relay.Press] [T.Disk.Engine] in
private theorem rays {q} (hq : q ∈ k.sky i) : ∃ a, q = ray a := by
  rcases hq with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨_, rfl⟩

omit [ArcTheory] [G.Fares] [HullTheory] in
private theorem price_det (a x) : Price 0 (venue n a x).det := by
  simpa using (h.background a x).price_det le_rfl

theorem reciprocal : Cue (k.sky i) (fun z => (venue n z.1 z.2).det⁻¹) := by
  refine ⟨(h.det k).lifts.inv (fun _ _ => (h.background _ _).det_ne), fun q hq => ?_⟩
  obtain ⟨_, rfl⟩ := rays k hq
  exact ((h.det k).ray hq).inv (fun _ _ => h.price_det _ _) (h.background _ _).low_det

theorem volume [ElemTheory] : Cue (k.sky i) (fun z => Kitchen.vol (venue n z.1 z.2)) := by
  refine ⟨(h.det k).lifts.neg.csqrt (fun _ _ => (h.background _ _).neg_det), fun q hq => ?_⟩
  obtain ⟨_, rfl⟩ := rays k hq
  exact ((h.det k).ray hq).neg.csqrt (h.background _ _).low_det.neg
    (fun _ _ => (h.price_det _ _).neg.sub (h.price_det _ _).neg)
    (fun _ _ => (h.background _ _).neg_det)

end Foundation
end

/-!
## The two earlier booths and checks

Choosing weather, pigments and factor algebra for the earlier runs.
A single angular spectrum serves all the main loads, which also
facilitates the second taper.

`Backlot.Approved` is the checklist:
* foundation and venues;
* admission of these albums (geometry portfolios);
* for the earlier short lenses, funding and angular probes (`Screen`);
* for fly lenses, transport in the warm grammar, with angular
  gates quiet at these positions (`Window`);
* rotation synchronization of tokens.

In return we obtain `commission` and `charter`, hence all operator
guarantees of `Receive`, and the remaining certificates, in particular
`legacy` with its echo decomposition and slit test.
-/

section

open ZoomCalc Silo Silo.Passport Crown Pen
variable [Request] [Design] [Forecast] [Zoom]
  [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine]

structure Backlot where
  i : G.Issue
  n : Brochure
  short : Bool

namespace Backlot
variable (b : Backlot) (k : Look)

abbrev full := Look.main .full
abbrev y := b.i.y
abbrev z := b.n.slip
abbrev lane := b.n.hall.lane
abbrev toll := k.toll b.y b.z
abbrev sky := k.sky b.i

abbrev stage := stageISO b.n
abbrev stave (c) (a) := (b.stage a).lobby.stave c
abbrev wing (c) (e) := Booth.ray b.n c e
abbrev glass (c) (a) := (b.stage a).lobby.glass c

variable [Relay.Head]

abbrev album := file b.n .full b.short
abbrev land := terrain (Booth.plan b.n k) (fun _ => b.album) (fun j => Fin.elim0 j)

abbrev offers := (b.land k).offers

def booth : Booth := ⟨b.short, b.sky k, Counter.Pool.ether (b.offers k)⟩
abbrev here := b.booth full
abbrev there := b.booth .side

abbrev Hosts := b.album.Valid (b.sky k) (b.toll k) (k.cells b.lane)

private theorem qualified [Glass.Theory] (h : b.Hosts k) :
    Qualified (fun _ => k.Ω b.y) (k.floor b.y) (b.offers k) :=
  ((b.booth k).diploma b.y _ _ h).deserves.qualified (k.ports _ _) le_rfl

section
variable [ArcTheory] [ElemTheory] [Glass.Theory] [HullTheory]
  [G.Fares] [TransferTheory] [FilterTheory]

theorem openFor (f : Foundation b.i b.n) (h : b.Hosts k) :
    (b.booth k).OK b.y b.n k where
  steps := f.steps
  valid := SkyTest.valid
  broad _ ha := Or.inl ha
  album := h
  lambda := f.lambda.ofK
  venue := f.background
  reciprocal := f.reciprocal k
  vol := f.volume k
  band := (b.qualified k h).bandwidth
  takes _ hf := Counter.Pool.seed hf

theorem main (f : Foundation b.i b.n) (h : b.Hosts full) (l) :
    b.here.OK b.y b.n (.main l) := by
  have o := b.openFor _ f h
  refine { o with album := h.mono Look.main_subset, takes := ?_ }
  let embed (j : (Booth.plan b.n (.main l)).Leaf) : (Booth.plan b.n full).Leaf :=
    ⟨.now, j.cell, Look.main_subset (Booth.contains _ _ j)⟩
  intro _ e
  apply o.takes
  rcases e with ⟨⟨j, k⟩, rfl⟩ | ⟨⟨j, k⟩, rfl⟩
  · exact (b.land full).offers_χ (embed j) k
  · exact (b.land full).offers_recip (embed j) k

end

open Geo Geo.Echo Silo.Tabs

abbrev rule (a e z) := ruling (b.wing a e z)
abbrev echo (a e) := rideOp (b.rule a e)

abbrev band := b.z.year.η * c 60

abbrev ink (a : Year.Cell) (e : Bool) (r : ℝ) : DSL.Palette Unit (Fin 3) := ⟨r, fun _ => b.rule a e⟩

structure Pass (a e) (m : DSL.Move) (r : ℝ) : Prop where
  legal : m.Legal r
  nonneg : 0 ≤ r
  limit : r ≤ b.band
  quality : (b.ink a e r).Quality (k.charge b.y) (k.charge b.y) b.z.year.η
  made (z) : Made (b.rule a e z)

theorem pass [SlideTheory] {d : Booth} (h : d.OK b.y b.n k)
    {E} (g : E ∈ (broadcast (d.tower b.y b.n k)).move) :
    ∃ a ∈ k.cells b.lane, ∃ e m r, E = b.echo a e m ∧ b.Pass k a e m r := by
  obtain ⟨j, m, leg, rfl⟩ := g
  obtain ⟨a, ha, e, eq⟩ := d.color_ray _ _ b.y j
  let r := (d.ink b.n k b.y j).band
  have s : d.ink b.n k b.y j = b.ink a e r := by
    exact congrArg (DSL.Palette.mk r) eq
  have q := h.quality j
  rw [s] at q
  refine ⟨a, ha, e, m, r, ?_, leg, (h.bounds j).1, (h.bounds j).2, q, SlideTheory.palette q ()⟩
  change rideOp ((d.ink b.n k b.y j).rule ()) m = _
  rw [eq]

abbrev tap (a j u z) := ((b.glass a u).χ j z : KC)
abbrev inv (a j u z) := ((b.glass a u).I j z : KC)

structure PairOf (a) (P : (E.Engine.Air → K4 × K4 → KC) → Prop) : Prop where
  gate (j) : P (b.tap a j)
  reciprocal (j) : P (b.inv a j)

theorem by_cell {P} (h : ∀ a ∈ k.cells b.lane, b.PairOf a P) :
    ∀ f ∈ b.offers k, P (f ∘ Prod.mk ()) := by
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · exact (h _ (Booth.contains _ _ i)).gate j
  · exact (h _ (Booth.contains _ _ i)).reciprocal j

structure Signal (a e) (t : Skein) (σ : ℝ) : Prop where
  earlier : Earlier b.i.ann b.y t
  funded : t.Funded (b.wing a e) (weather b.i) b.band σ (charge b.y)
  first : a.rank.val = 0 → t.k = 0
  early : a.rank.val ≤ 1 → t.k ≠ 1 ∧ t.diam ≤ b.y.nextDial.Odiam

structure Screen (a) : Prop where
  signal (e) : ∃ t σ, b.Signal a e t σ
  clear : b.PairOf a (Spectacle b.i)

def Quiet (f : E.Engine.Air → K4 × K4 → KC) :=
  ∀ x, Look.side.touches b.i x → ∀ p v w, f v (x, p) = f w (x, p)

structure Window (a) : Prop where
  reach {e m r} : b.Pass .side a e m r → Reach b.i (b.echo a e m)
  quiet : b.PairOf a b.Quiet

/-- Criteria to hire both booths. -/
structure Approved : Prop where
  floor : Foundation b.i b.n
  main : b.Hosts full
  side : b.Hosts .side
  turn {φ a c} : Dance b.i a c φ → venue b.n a = φ.pull (venue b.n c)
  hints (a) : a ∈ mainCells b.lane → b.Screen a
  fly (a) : a ∈ sideCells b.lane → a.rank.val = 4 → b.Window a
  spins (l) : b.here.Spins b.i b.n (.main l)
  spins_side : b.there.Spins b.i b.n .side

variable {b}

omit [Relay.Head] in
theorem Screen.window [G.Fares] (ci : b.i.Credible) {a} (h : b.Screen a) : b.Window a where
  reach {e m r} pass := by
    obtain ⟨t, _, s⟩ := h.signal e
    have lim := s.funded.limit
    exact .short (Loft.pathways ci) s.earlier
      ⟨_, m, r, rfl, pass.legal, pass.nonneg,
        by linarith only [pass.limit, lim, s.funded.yaw],
        s.funded.holds, pass.made⟩
  quiet :=
    ⟨fun j _ hx _ => (h.clear.gate j).still _ _ (Look.side.halo_of_touch ci hx),
     fun j _ hx _ => (h.clear.reciprocal j).still _ _ (Look.side.halo_of_touch ci hx)⟩

namespace Approved
variable (h : b.Approved)
include h

theorem window [G.Fares] (a) (ha : a ∈ sideCells b.lane) : b.Window a := by
  obtain ⟨hs, e | e⟩ := Finset.mem_filter.mp ha
  · exact (h.hints a (Finset.mem_filter.mpr ⟨hs, e⟩)).window h.floor.issue
  · exact h.fly _ ha e

theorem holds (a) (ha : a ∈ mainCells b.lane) (e) :
    ∃ t, Earlier b.i.ann b.y t ∧ ∀ z, t.Holds (b.wing a e z) := by
  obtain ⟨t, _, s⟩ := (h.hints a ha).signal e
  exact ⟨t, s.earlier, s.funded.holds⟩

private theorem quiet [G.Fares] [ArcTheory] {f} (hf : b.there.ether f) {x}
    (hx : Look.side.touches b.i x) (p v w) : f () (v, x, p) = f () (w, x, p) := by
  apply of_eventually_nhdsZ (x := (x, p)) (P := fun z => f () (v, z) = f () (w, z))
  refine Counter.Pool.agree hf (a := ((), v)) (b := ((), w)) fun s hs => ?_
  have hear := b.by_cell .side (fun a ha => (h.window a ha).quiet) s hs
  filter_upwards [disc_mem_nhdsZ (G.Wx.tiny b.y)] with z hz
  exact hear _ (Look.side.touching h.floor.issue hx (High.fst hz)) _ v w

variable [G.Fares] [ArcTheory] [ElemTheory] [Glass.Theory]
  [HullTheory] [TransferTheory] [FilterTheory]

theorem charter [SlideTheory] : b.there.Charter b.i b.n where
  ready := b.openFor _ h.floor h.side
  map := Loft.pathways h.floor.issue
  air := Look.audible
  reach e := by
    obtain ⟨a, ha, _, _, _, rfl, pass⟩ := b.pass _ (b.openFor _ h.floor h.side) e
    exact (h.window a ha).reach pass
  still hf _ p hx := h.quiet hf (Look.side_touches h.floor.issue hx) p
  spin := h.spins_side

theorem commission : b.here.Commission b.i b.n where
  issue := h.floor.issue
  ready := b.main h.floor h.main
  skies := rfl
  width := h.floor.venue_width
  tails a ha v e := by
    obtain ⟨ha, early⟩ := Finset.mem_filter.mp ha
    obtain ⟨t, _, s⟩ := (h.hints a ha).signal e
    exact ⟨t, s.earlier, s.funded.holds v, (s.early early).2⟩
  spin := h.spins

private theorem rides [SlideTheory] {l E}
    (he : E ∈ (broadcast (b.here.desk b.i b.n l)).move) :
    ∃ t wing m band σ,
      E = rideOp (fun a => ruling (wing a)) m ∧ Ride b.i b.z l t wing m band σ := by
  obtain ⟨a, ha, e, m, r, rfl, pass⟩ := b.pass _ (h.commission.ready l) he
  obtain ⟨t, σ, s⟩ := (h.hints _ (Look.main_subset ha)).signal e
  refine ⟨t, b.wing a e, m, r, σ, rfl, pass.legal, pass.limit, s.earlier,
    pass.made, pass.quality, s.funded, ?_, ?_, ?_⟩
  · rintro rfl; exact Finset.notMem_empty _ ha
  · rintro rfl; exact s.first (Finset.mem_filter.mp ha).2
  · rintro rfl; exact (s.early (Finset.mem_filter.mp ha).2).1

omit [G.Fares] [ElemTheory] [HullTheory] [TransferTheory] [FilterTheory] in
private theorem showThrough [StaffTheory] {f} (hf : b.here.ether f) :
    Spectacle b.i (Function.curry (f ())) := by
  obtain ⟨w, hw⟩ := (b.qualified _ h.main).width
  refine h.floor.day.pool (j := Prod.mk ()) hf (fun s hs v z => ?_)
    (b.by_cell full (fun a ha => (h.hints a ha).clear))
  have r : HolAt (joint s v.1) (v.2, z) := ⟨w, (hw s hs v.1).hol _⟩
  exact HolAt.comp (f := Prod.mk v.2) (g := joint s v.1) r ((HolAt.const v.2).pair .id)

variable [SlideTheory] [StaffTheory] [Press] [Chief] [Tabs.Theory]
  [CupTheory] [Crown.Theory] [Rotate.CrownTheory] [Score.Theory]
  [RawTheory] [Invoice.Theory] [Warden.RepairTheory] [Geo.Wind]
  [Stave.Theory] [RawTune] [Invoice.Guarantee] [DSL.ChartTheory]

theorem legacy : Legacy b.i b.z (b.here.oracle b.i b.n) where
  valid := h.commission.valid
  width := rfl
  base := rfl
  cost _ := rfl
  lambda := congrArg (fun g => (g.lam : KC)) h.floor.hall
  aperture := rfl
  signal _ := rfl
  width_cue := SkyTest.wide
  arc_cue := SkyTest.heard
  sky_cue hf x hx := by
    obtain ⟨_, hp, rfl⟩ := PoseSafe.halo_pocket h.floor.issue hx
    exact SkyTest.still hf hp zero_mem_delta
  venue _ := h.floor.cue full
  venue_width := h.floor.venue_width
  venue_symm a x := (h.floor.background a x).1
  venue_real a x j k := by change star (KC.ofK _) = KC.ofK _; simp
  venue_exact a x hx j k := congrArg (fun g : KMat 4 4 => KC.ofK (g j k)) (h.floor.quiet a x hx)
  echo := h.rides
  ether_uniform := by
    obtain ⟨w, hw⟩ := (h.commission.ready .full).band.fluid.width
    exact ⟨w, fun _ _ hf => hw _ hf ()⟩
  ether_hol hf a := (h.commission.ready .full).band.broad _ hf ((), a)
  ether_pose hf := (h.showThrough hf).pose
  ether_sky hf := (h.showThrough hf).still
  venue_dance := h.turn
  symmetry := h.commission.paired
  equal := h.commission.equal
  second_outside _ hx :=
    ⟨(Booth.Commission.second_outside hx).1,
      fun _ _ => (Booth.Commission.second_outside hx).2 _⟩

end Approved
end Backlot
end

section
namespace Backlot
open ZoomCalc Rotate Silo Silo.Passport Crown Pen
open scoped Matrix
variable [Zoom]

/-! ### Checking spin with annual evidence

The annual facing certificate handles the period group and
geometric rotations; extend the optical symmetry to include
the momentum dilation across the aperture in use.
-/

private theorem low_mul (i : Iso) {z : ℝ} {p : K4} (h : Low z p) :
    Low z (i.m *ᵥ p) := by
  have m : Price 0 i.mᵀ := by
    intro j k
    apply Price.one.of_abs_le
    rw [← sq_le_sq, one_pow]
    simpa [Matrix.transpose_apply] using calc
      i.m k j ^ 2 ≤ ∑ a, i.m a j ^ 2 :=
        Finset.single_le_sum (f := fun a => i.m a j ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      _ = (i.mᵀ * i.m) j j := by simp [sq, Matrix.mul_apply]
      _ = 1 := by simp [i.orth]
  rintro ⟨_, l, x⟩
  have y := m.mulVec x
  rw [Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec, zero_add] at y
  exact h ⟨_, l, y⟩

private theorem scale {r τ g s} {f f' : Pen.Glass K}
    {φ : Rotate.Map} {Y Ω c}
    (hc : 0 < c) (d : PhaseDomain φ Y c Ω Ω)
    (h : GlassMatch φ Y 1 false f f') (t : Glass.Test r τ g s f')
    (low : ∀ z ∈ Ω, Low r.b z.2) :
    GlassMatch φ Y c false f f' := by
  have p {z} (hz : z ∈ Y) (j) :
      f'.χ j (φ.lift c z) = f'.χ j (φ.lift 1 z) ∧
      c * f'.I j (φ.lift c z) = f'.I j (φ.lift 1 z) := by
    simp only [Rotate.Map.lift, one_smul]
    exact t.conic j _ _ _ hc (low_mul _ (low _ (d.sub hz))) (low _ (d.mapsTo hz))
  constructor
  · exact fun hz => (p hz (some false)).1.trans (h.χH hz)
  · exact fun hz => (p hz none).1.trans (h.χT hz)
  · intro e z hz
    exact (p hz (some (xor e false))).2.trans (by simpa only [one_mul] using! h.ih e hz)
  · intro z hz
    exact (p hz none).2.trans (by simpa only [one_mul] using! h.it hz)

variable [Request] [Design] [Forecast]

private theorem dance {i : G.Issue} {a b : E.Engine.Air} {φ}
    (h : Dance i a b φ) :
    ∃ u z, φ = .az u z ∧
      Round i.y.time.inherited i.y.time.slow (b 2-a 2) (b 0+u-a 0) ∧
      IntK (i.h.mz * (b 1+z-a 1)/(2*K.pi)) := by
  obtain ⟨d, rfl, ⟨p, rfl⟩ | ⟨p, rfl⟩⟩ := h
  · refine ⟨0, 0, Iso.az_zero.symm, ?_, ?_⟩
    · simpa using Round.neg p.round
    · simpa [neg_div] using p.spin.neg
  · refine ⟨d 0, d 1, rfl, ?_, ?_⟩
    · simpa [p, add_comm] using Round.zero
    · simp [add_comm, IntK.zero]

variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]
variable {b : Backlot} (hall : b.n.hall = b.i.h) {t}
    (evidence : Evidence b.y.time b.n .full t)
include hall evidence

private theorem venue_spin {φ a c} (step : Dance b.i a c φ) :
    venue b.n a = φ.pull (venue b.n c) := by
  obtain ⟨u, z, rfl, ht, hz⟩ := dance step
  rw [← hall] at hz
  have eq : floorplan b.n a = Breeze.base (.az u z) (floorplan b.n c) := by
    have m : NomMatch _ _ (floorplan b.n a) (floorplan b.n c) := evidence.nom_breeze ht hz
    funext x
    rw [Breeze.base, m (Set.mem_univ x), ← mul_assoc, ← mul_assoc, Iso.orth,
      mul_assoc, Iso.orth, one_mul, mul_one]
  exact (congrArg (fun g x => Matrix.map (g x) KC.ofK) eq).trans (Booth.base_pull ..)

variable [Glass.Theory] [ArcTheory] [Rotate.GlassTheory]

private theorem spins {k} (host : b.Hosts k) (d : Booth) : d.Spins b.i b.n k := by
  intro φ a a' step c Y hc dom
  refine ⟨dom, ?_, (φ.scalar_ofK b.n.hall.lam).symm⟩
  have sub : k.cells b.lane ⊆ all b.n .full := by
    cases k
    · exact Look.main_subset.trans (Finset.filter_subset ..)
    · exact Finset.filter_subset ..
  rcases φ with ⟨φ, s⟩
  change Dance _ _ _ φ at step
  obtain ⟨_, _, rfl, ht, hz⟩ := dance step
  rw [← hall] at hz
  intro i
  have hi := Booth.contains _ _ i
  have old := evidence.cell_breeze (star := s) (Y := Y) (sub hi) ht hz
  have year : i.year (d.tower b.i.y b.n k).m = b.z.year := by
    unfold Plan.Leaf.year
    cases i.stand <;> rfl
  rw [year]
  exact ⟨old.nom, old.stave, scale hc dom old.glass
    ((Glass.Theory.deserves (host.guard hi)).test a')
    ((k.ports Unit (Fin 3)).low ((), a'))⟩

omit hall in
/-- Simplified checklist given annual evidence. -/
theorem approve
    (f : Foundation b.i b.n)
    (main : b.Hosts full) (side : b.Hosts .side)
    (hints : ∀ a ∈ mainCells b.lane, b.Screen a)
    (fly : ∀ a ∈ sideCells b.lane, a.rank.val = 4 → b.Window a) :
    b.Approved :=
  ⟨f, main, side, venue_spin f.hall evidence, hints, fly,
    fun l => spins (k := .main l) f.hall evidence (main.mono Look.main_subset) _,
    spins f.hall evidence side _⟩

end Backlot
end

/-!
## The short chords for the earlier passes

The inner part of the earlier passes is at the **next**
vintage with a tuned choice of cell sets. Check both admissions
over the same spooled skein geometry:
* With no lip cells, the short spools have the rates of the
  incoming dial and satisfy `Earlier`.
* Their pose probes pass the visibility criterion and clear our
  margins, hence the inner portfolio and short screens for our lot.
* This leaves only the outer crossing credentials for the side
  pass, and fly windows (`Porch`). The `hiring` criterion also
  uses common resources such as the venue in the halo (`Base`)
  and the annual stamps (`Evidence`).
-/

section
namespace Backlot

open ZoomCalc Silo Silo.Passport Geo
variable [Request] [Design] [Forecast] [Zoom] [Block]
  [Widget] [Relay.Press] [T.Disk.Engine]
variable (b : Backlot)

abbrev shortCells := mainCells b.lane
abbrev cells := sideCells b.lane
abbrev seats (k : Look) := k.cells b.lane

omit [Widget] in
theorem seats_sub (k) : b.seats k ⊆ all b.n .full := by
  cases k
  · exact Look.main_subset.trans (Finset.filter_subset ..)
  · exact Finset.filter_subset ..

variable {b}

omit [Widget] in
theorem on_inset {a k} (ha : a ∈ inner (b.seats k)) : a ∈ b.shortCells := by
  obtain ⟨ha, r⟩ := mem_inner.mp ha
  cases k
  · exact Look.main_subset ha
  · obtain ⟨ha, s|s⟩ := Finset.mem_filter.mp ha
    · exact Finset.mem_filter.mpr ⟨ha, s⟩
    · omega

omit [Widget] in
private theorem inset {a} (ha : a ∈ b.shortCells) : a ∈ inner (all b.n .full) :=
  let h := Finset.mem_filter.mp ha
  mem_inner.mpr ⟨h.1, h.2.1⟩

variable (b)
abbrev year := b.n.vintage
abbrev wire := Wiring b.year
abbrev yaw := b.z.year.η

structure Base : Prop where
  floor : Foundation b.i b.n
  step : b.y.SendsTo b.z

namespace Base
variable {b} (h : b.Base)
include h

theorem prices : b.z.dialPrices = b.y.nextDialPrices :=
  Slip.dialPrices_step _ _ h.step.age_ne_zero h.step.page h.step.old h.step.x

theorem dial : b.z.dial = b.y.nextDial :=
  congrArg _ h.prices

theorem ann : b.year.ann = b.i.ann := congrArg Hall.ann h.floor.hall

theorem limit : b.z.yaw = over b.y := by
  unfold Slip.yaw over; rw [h.step.page, h.step.x]

theorem cost : b.z.annulusFee ≤ b.y.f / (b.y.page.v 245 : ℝ)^50 := by
  unfold Slip.annulusFee; rw [← h.step.x]
  have g : (b.y.page.v 245 : ℝ) ≤ b.z.page.v 245 :=
    Nat.cast_le.mpr (h.floor.steps.menu.le 245)
  have i : (1 : ℝ) ≤ b.y.page.v 245 := by xpay b.y.pos []
  exact div_le_div_of_nonneg_left b.z.pos.le (by positivity)
    ((pow_le_pow_left₀ (by positivity) g 50).trans (pow_le_pow_right₀ (i.trans g) (by decide)))

variable {a : Year.Cell} (ha : a ∈ b.shortCells)
include ha

omit h [Widget] in
private theorem slot :
    (row a = .low ∧ a.rank.val = 0) ∨
    (row a = .out ∧ a.rank.val = 1) ∨
    (row a = .high ∧ a.rank.val = 2) := by
  obtain ⟨_, hr, hl⟩ := Finset.mem_filter.mp ha
  unfold row
  split
  · split
    · exact (hl (isLip_iff.mpr ⟨Fin.ext (by assumption), by assumption⟩)).elim
    · exact .inl ⟨rfl, by assumption⟩
  split
  · exact .inr (.inl ⟨rfl, by assumption⟩)
  · exact .inr (.inr ⟨rfl, by omega⟩)

theorem cut : (row a).cut b.z false = 2 * b.y.nextDialPrices.δ := by
  rw [← h.prices]
  rcases slot ha with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> rfl

variable (g : b.wire)

omit h ha [Block] [Relay.Press] [T.Disk.Engine] in
private theorem diam (e) :
    (g.toLayout.skein false a e).diam = (row a).diam b.z.dial :=
  b.z.pattern_diam b.year.ann _

theorem earlier [Warrant] (e) :
    Earlier b.i.ann b.y (g.toLayout.skein false a e) where
  spun := g.spun false (inner_cell (inset ha)) e
  ann := h.ann
  dial := h.dial
  buffer := by rw [← h.prices]; rfl
  room := by rw [← h.prices]; rfl
  pitch := by rw [← h.prices]; rfl
  cost := h.cost
  scale := by rw [← h.ann]; rfl
  roof := rfl
  zeta := h.limit
  cut := h.cut ha
  shapes := by
    rw [diam, ← h.prices, ← h.dial]
    change ((row a).diam _ = _ ∧ (row a).fee _ = _ ∧ (row a).k = _) ∨
        ((row a).diam _ = _ ∧ (row a).fee _ = _ ∧ (row a).k = _) ∨
        ((row a).diam _ = _ ∧ (row a).fee _ = _ ∧ (row a).k = _)
    rcases slot ha with ⟨r, _⟩ | ⟨r, _⟩ | ⟨r, _⟩
    · left; rw [r]; exact ⟨rfl, rfl, rfl⟩
    · right; left; rw [r]; exact ⟨rfl, rfl, rfl⟩
    · right; right; rw [r]; exact ⟨rfl, rfl, rfl⟩
  side Y c := by
    have s := (g.grid _).side (inner_cell (inset ha)) rfl e c
    rw [ite_eq_right] at s
    · exact s
    · rcases slot ha with ⟨r, _⟩ | ⟨r, _⟩ | ⟨r, _⟩ <;> rw [r] <;> decide

omit h in
private theorem first (e) (early : a.rank.val = 0) :
    (g.skein false a e).k = 0 := by
  change (row a).k = _
  rcases slot ha with ⟨r, _⟩ | ⟨r, _⟩ | ⟨r, _⟩
  · rw [r]; rfl
  all_goals omega

private theorem early (e) (t : a.rank.val ≤ 1) :
    (g.skein false a e).k ≠ 1 ∧ (g.skein false a e).diam ≤ b.y.nextDial.Odiam := by
  rw [diam, ← h.dial]
  change (row a).k ≠ _ ∧ _
  rcases slot ha with ⟨r, _⟩ | ⟨r, _⟩ | ⟨r, _⟩
  · rw [r]; exact ⟨zero_ne_one, b.z.L_lt_O.le⟩
  · rw [r]; exact ⟨by norm_num [Row.k], le_rfl⟩
  · omega

variable (k : Look)

private theorem paid : b.z.Paid (b.toll k) false a :=
  Slip.paid_of (h.floor.steps.meter_ok k).toll (by
    rw [h.cut ha]
    apply le_trans _ (k.chip _)
    change 100 * (2 * (b.y.f * db b.y.page)) ≤ _
    xpay b.y.pos [])

omit ha

include g in
theorem margin : MarginD b.year false (b.seats k) (b.toll k) b.yaw where
  paid _ ha := h.paid (on_inset ha) k
  width := (h.floor.steps.meter_ok k).toll.wide_nonneg
  yaw := show 0 ≤ b.z.year.η by xpay b.z.year.pos []
  limit := yaw_limit g.fresh.seq (h.floor.steps.meter_ok k).toll le_rfl

theorem zone_halo {x} (hx : x ∈ zone b.year) : halo b.i x := by
  change |b.n.hall.level x| ≤ 2 * b.z.dial.Hdiam at hx
  rw [h.floor.hall, h.dial] at hx
  exact .of_le (hx.trans (mul_le_mul_of_nonneg_right (by norm_num)
    b.y.nextScale.Hdiam_pos.le))

theorem lining :
    Lining (k.charge b.y) (floorplan b.n) b.year.ann (zone b.year) where
  healthy := h.floor.healthy
  uniform := h.floor.wide.mono' (k.venue _)
  quiet a _ hx := by rw [h.floor.quiet _ _ (h.zone_halo hx), h.ann]

theorem solid [ArcTheory] {p} (hp : PoseSafe b.y p) (v : K → E.Engine.Air) :
    Tabs.Solid Tabs.arc (fun t => floorplan b.n (v t) (b.i.ann.pocketChart (p t))) := by
  have r := h.floor.pose hp v
  let f t := (floorplan b.n (v t) (b.i.ann.pocketChart (p t))).det
  have det t : Price 0 (f t) := by
    dsimp only [f]; simpa only [mul_zero] using (h.floor.healthy (v t) (b.i.ann.pocketChart (p t))).price.detZ
  refine ⟨r.entry, Tabs.arc_firm.mpr ⟨0, ⟨det 0, (h.floor.healthy _ _).det_low⟩, ?_⟩⟩
  rw [add_zero]
  exact fun _ ht => r.detZ.high_sub (fun t _ => det t) ht zero_mem_delta

variable [Warrant]

omit h in
private theorem placed (ha : a ∈ b.shortCells) :
    Posted g.toLayout false a (b.stave a) := by
  change Posted _ _ _ (Passport.stave (b.n.stave _ _))
  rw [stave_inner (inset ha)]
  exact (g.stamp false (inner_cell (inset ha))).sky

variable [G.Fares]

include ha in
private theorem see {p} (hp : PoseSafe b.y p) {e} (v : K → E.Engine.Air)
    (m : ∃ t ∈ delta, Stave.Bright ((b.wing a e (v t)).chart.pad (b.i.ann.pocketChart (p t))))
    {r} (hr : r ≤ b.z.yaw) :
    (g.skein false a e).Sees r (b.i.ann.pocketChart ∘ p) := by
  obtain ⟨_, ht, d⟩ := m
  exact Echo.Sees.mono
    (hp.1.sees (h.earlier ha g e) ⟨_, (placed g ha).holds _ _, _, ht, bright_pos d⟩)
    le_rfl le_rfl le_rfl hr

include ha g in
private theorem short : Short b.i (b.stave a) where
  empty z := congrArg (·.flag) ((placed g ha).sail z)
  legal _ _ := (g.stamp false (inner_cell (inset ha))).legal ((placed g ha).holds _ _)
  visible e := by
    have lim : 0 ≤ b.z.yaw := by rw [h.limit]; xpay b.y.pos []
    exact ⟨_, h.earlier ha g e, fun _ => (placed g ha).holds _ _,
      fun hp v m => h.see ha g hp v m lim⟩

variable [Relay.Head] [ArcTheory]

theorem clearance : ClearD g false (b.sky k) (b.toll k) b.album (b.seats k) b.yaw where
  valid := SkyTest.valid
  nominal := by
    rintro _ ⟨q | ⟨_, _, hp, rfl⟩, n⟩
    · exact (n q).elim
    · exact h.solid (k.safe h.floor.issue hp) _
  fair _ hi e := by
    rintro _ ⟨q | ⟨_, v, hp, rfl⟩, n⟩ m
    · exact (n q).elim
    refine ⟨_, rfl, h.see (on_inset hi) g (k.safe h.floor.issue hp) v m ?_⟩
    let a := h.margin g k
    exact le_trans (by linarith only [a.width, a.yaw]) a.limit

variable [Geo.Pair]

theorem inner :
    Inner (b.sky k) (b.toll k) b.album (b.seats k) b.year.ann (zone b.year) b.yaw
      (g.skein false) :=
  inner_file (b.seats_sub _) (h.lining k) (h.margin g k) (h.clearance g k)

include g

theorem hosts : b.Hosts full :=
  (h.inner g _).valid.mono (fun _ ht =>
    mem_inner.mpr ⟨ht, (Finset.mem_filter.mp ht).2.1⟩)

include ha
open Pen Pen.Glass

theorem screen [ElemTheory] [Geo.Wind] [StaffTheory] : b.Screen a where
  signal e :=
    ⟨_, _, h.earlier ha g e,
      ((h.inner g full).bill (mem_inner.mpr ⟨ha, (Finset.mem_filter.mp ha).2.1⟩)).funded e,
      first ha g e, h.early ha g e⟩
  clear := by
    let p := b.album
    let τ := p.leaflet.tau a
    have t : ExactPrice (b.z.year.pen a 20000) τ := ((h.hosts g).guard ha).pitch
    have z := h.floor.steps.budget full
    have thin : Price (width b.y) τ := t.price.mono
      ((z.fits.trans z.porch).trans (b.z.year.width_bounds (Year.penPage a) 20000).1)
    have band : ExactPrice (3 * b.y.nextDialPrices.pi) (bandK b.z) := by
      rw [← h.prices]; simpa [bandK] using b.z.dial_pi.pow 3
    have eq : p.band a = fun _ _ => bandK b.z :=
      (name_file (b := b.n) (q := .full) Finset.Subset.rfl).band a (inset ha)
    let make' v := make τ (p.base v) (b.stave a v)
    have c := h.short ha g
    constructor
    · intro j
      change Spectacle _ (fun v z => ((make' v (p.band a v)).χ j z : KC))
      rw [eq]; exact c.tap h.floor.day thin t.ne_zero band _ j
    · intro j
      change Spectacle _ (fun v z => ((make' v (p.band a v)).I j z : KC))
      rw [eq]; exact c.inv h.floor.day thin t.ne_zero band _ j

end Base

/-- Side certificate still due from geometry: outer crossing
against the inner zone, warm fly edges. -/
structure Porch [Relay.Head] : Prop where
  outer : Outer (b.sky .side) (b.toll .side) b.album b.cells b.year.ann (zone b.year) b.yaw
  fly (a) : a ∈ b.cells → a.rank.val = 4 → b.Window a

theorem hiring [Relay.Head] [Relay.Loom] [Warrant] [G.Fares] [ArcTheory] [Geo.Pair]
    [ElemTheory] [Geo.Wind] [StaffTheory] [Pen.Glass.Theory] [Rotate.GlassTheory]
    (h : b.Base) (g : b.wire)
    {t} (evidence : Evidence b.y.time b.n .full t)
    (porch : b.Porch) :
    b.Approved :=
  approve evidence h.floor (h.hosts g) ((h.inner g _).merge porch.outer)
    (fun _ ha => h.screen ha g) porch.fly

end Backlot
end

/-!
## Fly window compatibility

In the side pass we get the remaining Porch certificate:
* At fourth rank, long movements respect the warm weather and
  angular probes are sky-invariant on the zone, by glider
  stationarity in the venue and the echo price. Criterion `Rest`.
* For crossing with shorter chords, we can place a geometry
  order clearing the Awake tests. See `balcony`.

Still to be checked at application time: the stage bill, roomy
widths, stationarity itself (from glider receipts). In a private
lane there are no fourth-rank cells (by rank check).
-/

namespace Backlot

open ZoomCalc Silo Silo.Passport Relay Geo
variable [Request] [Design] [Forecast] [Zoom] [Block]
  [Widget] [Press] [T.Disk.Engine]

variable (b : Backlot)

abbrev lot : Lot := ⟨.full, b.short, b.cells⟩
abbrev rate := b.toll .side

/-- Stationarity for an active fourth-rank glider cell:
the echo window criterion, and angular gates independent of sky
when base quietness reaches twice the absolute level. -/
structure Rest (a : Year.Cell) : Prop where
  echo (e) : Fly.Echoes b.n.hall b.z (floorplan b.n) (b.wing a e)
  still {x} : (∀ v y, |b.n.hall.level y| ≤ 2 * |b.n.hall.level x| →
      b.n.nom v y = b.n.hall.ann.gCart y) →
    ∀ p v w j, (b.glass a v).χ j (x, p) = (b.glass a w).χ j (x, p) ∧
      (b.glass a v).I j (x, p) = (b.glass a w).I j (x, p)

variable {b}

omit [Widget] in
theorem layer {a} (ha : a ∈ b.lot.outer) : a.rank = 4 := by
  obtain ⟨ha, d⟩ := mem_outer.mp ha
  obtain ⟨_, e|e⟩ := Finset.mem_filter.mp ha
  · omega
  · exact Fin.ext e

omit [Widget] in
theorem in_stock (lane : b.lane = .main) :
    b.lot.outer ⊆ Press.cells .full := by
  intro a ha
  obtain ⟨ha, d⟩ := mem_outer.mp ha
  exact (mem_cells_relay (sector_relay.mpr ⟨d, lane⟩)).mp
    (b.seats_sub .side ha)

namespace Base
variable (h : b.Base)
include h

private theorem price :
    wakeFee b.z b.rate ≤ G.Wx.extra b.y ∧
    b.band + 1000 * b.z.dialPrices.Δ ≤ G.Wx.extra b.y := by
  unfold wakeFee
  rw [b.z.prices_room, h.step.page]
  have m : b.y.page.Next b.z.year.menu := h.floor.steps.menu
  have e : b.z.year.x = b.y.f := h.step.x
  rw [show b.rate.cap = b.z.year.uCap from rfl, h.step.x]
  unfold Backlot.band
  xpay b.y.pos [m, e]

variable [G.Fares]

theorem wake {p} (hp : Loft b.i p) (v : K → E.Engine.Air) :
    Wake b.n b.rate (fun t => (v t, b.i.ann.pocketChart (p t))) := by
  obtain ⟨_, hs, _, q⟩ := hp
  have r := Loft.room h.floor.issue hs q.zone
  unfold Wake
  rw [h.floor.hall]
  refine ⟨p, q.arc, _, mul_pos (by norm_num : (0 : K) < 10) b.y.nextScale.Hdiam_pos,
    fun t ht => ?_⟩
  have z := r.plan.stay q.zone (q.move ht)
  exact ⟨r.plan.band z, rfl, Loft.volume (r.plan.field z),
    high_pi_iff.mpr (fun j => (q.move ht j).mono (h.price.1.trans (r.width j))),
    (r.relative (q.move ht) _).mono h.price.1, fun x hx => h.floor.quiet _ x (.of_le hx)⟩

theorem quiet_when {x} (hx : Look.side.touches b.i x) :
    ∀ v y, |b.n.hall.level y| ≤ 2 * |b.n.hall.level x| → b.n.nom v y = b.n.hall.ann.gCart y := by
  rw [h.floor.hall]
  intro v y hy
  rw [← base_calm v b.n.nom]
  exact h.floor.quiet _ y (.of_le (hy.trans (Look.touch_volume h.floor.issue hx)))

theorem window [Echo.FlowTheory] {a} (r : b.Rest a) : b.Window a where
  reach {e m band} pass := by
    have raw := r.echo e
    rw [h.floor.hall] at raw
    obtain ⟨_, hr⟩ := raw pass.made _ _ pass.nonneg
      ((add_le_add_left pass.limit _).trans h.price.2) m pass.legal
    exact Loft.reach h.floor.issue le_rfl h.floor.quiet hr
  quiet :=
    ⟨fun j _ hx p v w =>
        congrArg KC.ofK (r.still (h.quiet_when hx) p v w j).1,
     fun j _ hx p v w =>
        congrArg KC.ofK (r.still (h.quiet_when hx) p v w j).2⟩

end Base

theorem private_lane [Head] (lane : b.lane ≠ .main)
    (rank : ∀ a ∈ T.Disk.Engine.cells, a.rank = 3) :
    b.Porch := by
  have none {a} (ha : a ∈ b.lot.outer) : False := by
    have r := layer ha
    obtain ⟨ha, d⟩ := mem_outer.mp ha
    have s := rank a ((mem_cells_disk (sector_disk.mpr ⟨d, lane⟩)).mp
      (b.seats_sub .side ha))
    exact (by decide : (4 : Year.Rank) ≠ 3) (r.symm.trans s)
  refine ⟨⟨Portfolio.valid_empty.mono (fun _ ha => (none ha).elim), fun ha => (none ha).elim⟩,
    fun _ ha r => ?_⟩
  exact (none (mem_outer.mpr ⟨ha, by omega⟩)).elim

open Stage

abbrev bill (b : Backlot) (w : ℝ) : Stagebill := ⟨1, b.n, w⟩

abbrev order (b : Backlot) (w : ℝ) := Order.single (b.bill w) b.lot b.rate

variable [G.Fares] [ArcTheory]

namespace Base
variable (h : b.Base) {w : ℝ}
include h

private theorem aware : (b.order w).Aware (b.sky .side) := by
  rintro _ ⟨q | ⟨p, v, hp, rfl⟩, n⟩
  · exact (n q).elim
  have safe := Look.side.safe h.floor.issue hp
  have arc := safe.1.cart h.floor.issue
  refine ⟨_, ⟨arc, ?_, ?_, ?_⟩, rfl⟩
  · intro d
    cases d <;> exact h.solid safe v
  · intro d a _ _
    cases d <;> exact h.wake hp v
  · rintro (_|_) a ha s <;> exact (s (layer ha)).elim

omit [G.Fares] [ArcTheory] in
theorem labor : Order.Rate b.rate b.z.year :=
  ⟨(h.floor.steps.meter_ok .side).toll.charge_max, .inl rfl⟩

variable [Head] [Echo.FlowTheory]
  [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
  [Rider] [Relay.Treaty]

/-- Porch in the main lane. Only needs the order with one year and
fly outer layer. -/
theorem balcony (lane : b.lane = .main) {p : Province} (ok : p.OK)
    (bill : (b.bill w).OK p)
    (roomy : Roomy b.rate 1 b.z w .full 4)
    (rest : ∀ a ∈ b.lot.outer, b.Rest a) :
    b.Porch := by
  have paid : b.lot.Paid (b.bill w) b.rate :=
    ⟨in_stock lane, fun _ ha => by rw [layer ha]; exact roomy⟩
  have order : (b.order w).OK p := by
    refine ⟨Stagebill.OK.solo bill, ?_, fun _ => rfl, fun q => Bool.noConfusion q, h.labor⟩
    rintro (_|_) <;> exact paid
  have outer := (Treaty.give ok order h.aware).outer false
  rw [← bill.hall] at outer
  exact ⟨outer, fun _ ha r => h.window (rest _ (mem_outer.mpr ⟨ha, by omega⟩))⟩

end Base
end Backlot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Era
