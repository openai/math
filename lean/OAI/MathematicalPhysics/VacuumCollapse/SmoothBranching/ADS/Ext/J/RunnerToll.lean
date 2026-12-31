module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerGalleryContract
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Fares through the junction

Interface between the chamber operations and year-to-year data.
ADS `dstations`.

All stages of the junction solve can now be set up on one bench
(matching chamber and purse data). This file includes:

* `Bench.Entry` ingredients: lead eligibility; vacuum entrance and
  recovery window in the blank system.
* `Bench.Entry.restart`: from accuracy with the blank system to an
  initial (low) through-price in active, at the new front.
* `Bench.Stop.storm`: recovering and earning both tiers fully in active,
  after raising tests via rescue.
* `Doze.station`, `Doze.next`: carrying placement prices to the outgoing
  metric. In particular this performs the weld to the incoming GA of
  the next year.
* `Bench.stand`: constructing a bench from anchor readiness, via training
  traceback and the chart gallery.
* `Bench.Stand.ticket`: packaging all low junction conditions on that
  bench.

Here we work locally to year data, without the global iteration in
view; also without the solver details or the optics side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

noncomputable section

section
namespace Bench

open ZoomCalc D Basin
open Raw (PriceOn)

variable [Request] [Design] [Forecast] [Zoom]

variable {r : Purse} (u : Bench r)
variable {G : Rest} {wa : ℝ} {j : Metric}
  {k : Wind r.active}

/-! ## Clocks after freezing -/

public theorem period_iff (a : Sky) :
    Chamber.Period u.s a ↔ D.Beat .merged r.y.time r.h.mz (still a) :=
  ⟨fun h => ⟨h.2, still_two _, h.1⟩, fun h => ⟨h.round.2, h.spin⟩⟩

public theorem period_of_beat {a : Sky} (h : D.Beat .merged r.y.time r.h.mz a) :
    Chamber.Period u.s a :=
  ⟨h.round.2, h.spin⟩

public theorem live (h : r.Ready 16 .merged k) :
    u.c.Live u.s u.allow k := by
  refine ⟨⟨?_, ?_, h.g_joint, ?_, ?_⟩, ⟨?_, h.f_joint, ?_, ?_, ?_⟩⟩
  · simpa only [Cadence.project_zero, Wind.metric_zero] using! h.g_symm 0
  · simpa only [Cadence.project_zero, Wind.metric_zero] using! h.g_real 0
  · simpa only [Cadence.project_zero, Wind.metric_zero] using! h.g_price 0
  · intro a ha
    have p := h.beats.metric ((u.period_iff a).mp ha)
    simpa only [still_two, Sky.turn_still] using p
  · simpa only [Cadence.project_zero, Wind.program_zero] using! h.paired 0
  · simpa only [Cadence.project_zero, Wind.program_zero] using! h.f_price 0
  · intro a ha
    have p := h.beats.program ((u.period_iff a).mp ha)
    simpa only [still_two, Sky.turn_still] using! p
  · rintro i X hx a Y rfl
    exact h.awakens a i Y hx

variable {u}

public theorem ready (t : u.c.Ticket u.s G wa j)
    (h : u.c.Live u.s u.allow k) :
    r.Ready 16 .merged k where
  lo := by norm_num
  hi := by norm_num
  beats := .merged fun a ha =>
    have per := u.period_of_beat ha
    ⟨h.wears.periodic a per, h.plays.periodic a per⟩
  g_symm _ _ := unmat_sym _ (h.wears.sym _)
  g_real _ _ := unmat_real _ (h.wears.real _)
  paired _ i _ := h.plays.paired i _
  g_joint := h.wears.wide
  f_joint := h.plays.wide
  g_price a := h.wears.turn_price t a
  f_price _ i _ := h.plays.price i _
  awakens a i X hx := h.plays.support i _ hx a X rfl

local notation "C" => u.c
local notation "S" => u.s

/-! ## Crossing from blank to active -/

/-- Conditions at the gate. -/
public structure Entry (u : Bench r) : Prop where
  anchor : Anchored u.c u.s
  valid : r.Valid
  front : r.Storm (gate u.c) 0.47 17 .refinement u.lead

namespace Entry

variable (e : Entry u)
include e

public theorem lead : u.c.Live S u.allow u.lead :=
  u.live ((e.front.toReady.refine e.valid.merge).mono (by norm_num) (by norm_num))

theorem paid {X} (hx : X ∈ door C (gate C)) :
    Price (r.tier 0.47 X) ((u.lead.take 0).F1 X) :=
  e.front.pays 0 X hx

theorem base {X} (hx : X ∈ door C (gate C)) :
    Price (55.47 * u.c.p) ((u.lead.take 0).F1 X) := by
  have w := r.le_tier (l := 0.47) (by norm_num) (by norm_num) X
  rw [show (55 + 0.47 : ℝ) = 55.47 by norm_num] at w
  exact (e.paid hx).mono w

public theorem due : PriceOn (u.c.lowTrail S) (55.47 * u.c.p) u.c.due :=
  Chamber.price_due e.anchor (fun _ _ => e.base) (Set.Subset.refl _)

/-- Crossing for any merged wind at the slightly higher program price. -/
theorem gap [RawTheory]
    (h : r.Ready 17 .merged k) {σ : Type} [Finite σ] {t : r.blank.Take σ}
    (d : u.c.Dry t) (eq : t.g0 = k.g 0) :
    Price (40.95 * u.c.p) (t.F - (k.take 0).F1) := by
  rw [show (40.95 : ℝ) = 17 + 23.95 by norm_num]
  have a := h.charged_zero e.valid
  exact e.valid.gap 0 _ _ 17 t h.lo h.hi a.fine a.bid.g
    (by simpa only [Cadence.project_zero] using h.f_price 0)
    (by simpa only [Cadence.project_zero] using h.g_symm 0)
    d.fine d.sym d.warm d.sky (eq.trans k.metric_zero.symm)

public theorem entrance [RawTheory] {σ : Type} [Finite σ] (t : r.blank.Take σ)
    (d : u.c.Dry t) (eq : t.g0 = u.lead.g 0) :
    PriceOn (u.c.Trail S (gate C)) (40.95 * u.c.p) t.F := by
  have g := e.gap (e.front.toReady.refine e.valid.merge) d eq
  have pos : 0 ≤ u.c.p := r.p_pos.le
  rw [← sub_add_cancel t.F (u.lead.take 0).F1]
  exact fun X hx => (g X).add ((e.base (e.anchor.trail_door hx)).mono
    (mul_le_mul_of_nonneg_right (by norm_num) pos))

public theorem window [RoomTheory] [ArcTheory]
    {σ : Type} [Finite σ] (t : r.blank.Take σ) (d : u.c.Dry t) :
    t.Rec (u.c.lowTrail S) (110 * u.c.p) (Studio.gain u.c.z 0) := by
  obtain ⟨_, p⟩ := e.anchor.frame
  exact (e.valid.blank_window _ _ _ (e.anchor.trail_start (low_front _))
    ((low_channel p).doorWide e.anchor)).recover t d.sky rfl d.fine d.sym d.warm

/-- On returning with a metric from the low solve, change just the metric
and cross back to active. The result is eligible at a through-price
just shy of the achieved low price. -/
public theorem restart [RawTheory] (t : u.c.Ticket u.s G wa j)
    (f : k.f 0 = u.lead.f 0) (h : u.c.Wears S (k.g 0)) (good : u.c.Sleep S (k.g 0)) :
    u.c.Live S u.allow k ∧
    PriceOn (u.c.lowTrail S) (40.4 * u.c.p) (u.c.arrears k) := by
  have hk : u.c.Live S u.allow k := ⟨h, by rw [f]; exact e.lead.plays⟩
  refine ⟨hk, ?_⟩
  have funded : r.Ready 17 .merged k :=
    { ready t hk with
      lo := by norm_num
      hi := by norm_num
      f_price := by
        intro a i X
        change Price _ (k.f 0 i (a.turn.pos X))
        rw [f]
        exact e.front.f_price (still a) i X }
  obtain ⟨_, _, b, d, eq, paid⟩ := good
  have pos : 0 ≤ u.c.p := r.p_pos.le
  change PriceOn _ _ ((k.take 0).F1 - u.c.due)
  rw [← sub_sub_cancel b.F (k.take 0).F1]
  exact PriceOn.sub
    ((paid.mono (mul_le_mul_of_nonneg_right (by norm_num) pos)).sub
      (fun X _ => (e.gap funded d eq X).mono (mul_le_mul_of_nonneg_right (by norm_num) pos)))
    (e.due.mono (mul_le_mul_of_nonneg_right (by norm_num) pos))

end Entry

/-! ## Paying both tiers -/

/-- After rescue: arrears tested very accurately; exact agreement
of metric and program with the lead outside the chamber sleeve. -/
public structure Stop (u : Bench r) (k : Wind r.active) : Prop where
  live : u.c.Live u.s u.allow k
  same (X : K4) : ¬Price (u.s.fy (0.34 * u.s.w)) (u.c.ann.level X) →
    k.g 0 X = u.lead.g 0 X ∧ ∀ i, k.f 0 i X = u.lead.f 0 i X
  tapped : u.c.Tapped u.s (20 * u.c.top) (u.c.carry u.s (u.c.arrears k))

namespace Stop

variable (h : u.Stop k) (e : Entry u) (t : u.c.Ticket u.s G wa j)
include h e

public theorem same_reef :
    r.SameOn k u.lead 0 (r.door (reef S)) :=
  e.valid.sameOn
    (fun X hx => (h.same X (Anchored.reef_far (c := C) hx)).1)
    (fun i X hx => (h.same X (Anchored.reef_far (c := C) hx)).2 i)

variable [RawTheory] [Logic.Theory] [HullTheory]
include t

theorem rear :
    Set.EqOn (k.take 0).F1 (u.lead.take 0).F1 (r.door (reef S)) :=
  e.valid.rear_vac (w := k) (w' := u.lead) (a := 0) (φ := reef S)
    (h.live.fine t) (e.lead.fine t) e.anchor.reef_at (h.same_reef e)

theorem rear_paid {X} (hx : X ∈ r.door (reef S)) :
    Price (r.tier 0.33 X) ((k.take 0).F1 X) :=
  by rw [h.rear e t hx]; exact (e.paid (e.anchor.reef_gate hx)).mono (r.tier_mono (by norm_num) _)

end Stop

local notation "P" => u.c.p
local notation "T" => u.c.top
local notation "W" => u.c.toolWidth

private theorem wages : 100000*W ≤ 0.001*P ∧ 0 < W ∧
    Studio.gain u.c.z 0 ≤ 0.001*P ∧ 100*P ≤ T :=
  ⟨by eprice [u.c.z.pos], u.c.tool_pos, by eprice [u.c.z.pos], r.p_le_P⟩

namespace Stop
variable [RawTheory] [Logic.Theory] [HullTheory]
  [RoomTheory] [ElemTheory] [ArcTheory] [Studio.BonusTheory] [RecoveryKit]
  (h : u.Stop k) (e : Entry u) (t : u.c.Ticket u.s G wa j)
include h e t

theorem late_pay :
    PriceOn (late C S) (55.33*P) (k.take 0).F1 := by
  have v := late_channel t.proper
  obtain ⟨a, b, g, d⟩ := wages (u := u)
  have w := (ready t h.live).charged_zero e.valid
  have win := e.valid.window 0 (k.program 0) (late C S)
    (e.anchor.trail_start (late_front _)) (v.doorWide e.anchor)
  refine h.live.recover (p := 55.33*P) (hi := 110*P) t e.lead v (Set.Subset.refl _) win
    (by linarith only [a, b, g])
    ((e.due.subset v.sub).mono (by linarith only [a, b])) ?_
    (h.rear e t) (h.tapped.mono (by linarith only [a, b, d]))
  have le : 55.33*P + 100000*W ≤ 60*P := by linarith only [a, b]
  exact fun X _ => (w.vac_price e.valid X).mono le

theorem high_pay :
    PriceOn (offshore C S) (8.66*T) (k.take 0).F1 := by
  have v := offshore_channel t
  have sub : offshore C S ⊆ r.outer r.start :=
    fun _ hx => ⟨e.anchor.trail_start (late_front _) hx.1, hx.2⟩
  have w := ready t h.live
  have gap : Set.EqOn (k.take 0).F (k.take 0).F1 (offshore C S) :=
    fun _ hx => (w.charged_zero e.valid).vac_exact e.valid w.sheltered_zero (sub hx)
  have win := e.valid.outer_window 0 (k.program 0) _ sub (v.doorWide e.anchor)
  obtain ⟨a, b, g, d⟩ := wages (u := u)
  refine h.live.recover (p := 8.66*T) (hi := 100*T) t e.lead v (fun _ hx => hx.1) win
    (by linarith only [a, b, g, d])
    (Chamber.price_due e.anchor ?_ v.sub) ?_
    (h.rear e t) (h.tapped.mono (by linarith only [a, b, d]))
  · intro X hx hy
    apply (e.paid hy).mono
    rw [Purse.tier, ite_eq_right (sub hx).2]
    change _ ≤ _ * T
    linarith only [a, b, d]
  · intro X hx
    change Price _ ((k.take 0).F X - (k.take 0).F1 X)
    rw [gap hx, sub_self]
    exact Price.zero

public theorem storm : r.Storm u.s.front 0.33 16 .merged k := by
  apply (ready t h.live).zero e.valid
  intro X hx
  rcases Anchored.cover (c := C) (s := S) hx with hj | hr
  · rw [Purse.tier]
    split
    · rw [show (55+0.33 : ℝ) = 55.33 by norm_num]
      exact h.late_pay e t X hj
    · rw [show (8+2*0.33 : ℝ) = 8.66 by norm_num]
      exact h.high_pay e t X ⟨hj, by assumption⟩
  · exact h.rear_paid e t hr

end Stop

end Bench
end

/-! ## Returning to the anchors

We need two placement statements for the metric. At through-depth it
should agree to the next anchor scale with that anchor; this comes from
the quiet weld and the outgoing quiet-edge accuracy. Also we must pay
the lower pilot accuracy on the station slab; this uses just ordinary
placement.
-/

open scoped XPay

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] {c : Chamber} {s : Stage}
  {G : Rest} {en : ℝ} {j : Metric}

namespace Chamber.Doze
open scoped Ultra.Auction

variable [RoomTheory]

local notation "ι" => algebraMap K KC

attribute [local price_def] Params.frontCost

/-! ### Depth estimates at the new front -/

omit [RoomTheory] in
theorem shallow {x : K} (h : x ∈ Set.Icc 0 (10 * s.front)) :
    Price s.frontCost x := by
  have a := (Price.ofNat 10).mul (Price.mon s.frontCost)
  rw [zero_add] at a
  exact a.of_le h.1 h.2

theorem behind (p : c.Proper s G) {u} (hu : u ∈ s.U)
    (h : c.depth s u ∈ Set.Icc 0 (10*s.front)) :
    High (s.fy (0.31*s.w)) (s.α * u 2) ∧
    Low (s.fy (1.04*s.w)) (s.α * u 2) := by
  have pf := shallow h
  constructor
  · have pn := p.price_normal hu (by xpay s.weight_pos [])
      (p.exact_xJ.price.sub (pf.mono (by xpay s.weight_pos [])))
    exact pn.high (by xpay s.weight_pos [])
  · intro n
    have pn := p.price_delta_depth hu (by xpay s.weight_pos []) n.price
    have high := (pn.add (pf.mono (by xpay s.weight_pos [])))
    change Price _ (c.xJ - c.depth s u + _) at high
    rw [sub_add_cancel] at high
    exact p.exact_xJ.low (high.high (by xpay s.weight_pos []))

theorem outward (p : c.Proper s G) {b : ℝ} {ga : Metric} {g : MF}
    {u} (hu : u ∈ s.U)
    (h : Price b (c.pullG s g u - (c.pullG s ga u).map ι)) :
    Price (b - s.fy 4) (g (c.pen s u) - (ga (c.pen s u)).map ι) := by
  rw [Room.pullG, Room.pullG, ← c.toPenG_map s, ← map_sub] at h
  have a := p.kit.fromPenG_price hu h
  rwa [p.kit.from_to_G hu] at a

variable {g g' : MF} (h : c.Doze s G g) (t : c.Ticket s G en j)
  (diff : Price (39*c.p) (g' - g))
include h t diff

public theorem station (X : K4) (lo : 0 ≤ c.ann.level X)
    (hi : Price (s.fy (0.322*s.w)) (c.ann.level X)) :
    Price (s.fy (0.75*s.cost)) (g' X - (c.ann.gCart X).map ι) := by
  refine Price.sub_trans ((diff X).mono ?_) ?_
  · simp only [p, Year.p, Fin.val_zero, pow_zero, mul_one]
    xpay s.weight_pos [t.currency.future, t.currency.advance]
  obtain ⟨u, hu, rfl⟩ := t.proper.kit.pen_onto (t.proper.in_sleeve
    (hi.mono (by xpay s.weight_pos [])))
  have k := h.placed u hu lo hi
  rw [Rest.gc, ← t.proper.kit.pullG_ann hu] at k
  exact (outward t.proper hu k).mono (by xpay s.weight_pos [])

public theorem next {ga : Metric}
    (weld : Gallery.Weld c.toRoom s G c.z.junction ga c.b c.shh)
    (X : K4) (hx : c.ann.level X ∈ Set.Icc 0 (10 * s.front)) :
    Price (c.z.f * c.z.menu.v 233.97) (g' X - (ga X).map ι) := by
  refine Price.sub_trans ((diff X).mono (by eprice [c.z.pos])) ?_
  obtain ⟨u, hu, rfl⟩ := t.proper.kit.pen_onto (t.proper.in_sleeve
    ((shallow hx).mono (by xpay s.weight_pos [])))
  obtain ⟨near, far⟩ := behind t.proper hu hx
  refine (outward t.proper hu ((h.tether u hu hx.1 hx.2).sub_trans ?_)).mono ?_
  · rw [← Matrix.map_sub]
    · have cost : c.z.f * c.z.menu.v 233.985 ≤ c.z.f * c.z.menu.v 233.99 := by xpay c.z.pos []
      exact fun i j => ((weld.through near far).mono cost i j).ofK
    · exact map_sub _
  · xpay s.weight_pos [t.currency.future]

end Chamber.Doze

/-! ## Inheriting the trained jump -/

open T.Glide
open scoped Matrix

omit [Request] [Design] [Forecast] in
theorem dil_coord (a : K) (u : K4) :
    HolAt (dil a) u ∧ T.Glide.jac (dil a) u = Matrix.diagonal (dilWeight a) := by
  have rewrite : dil a = fun x => Matrix.diagonal (dilWeight a) *ᵥ x :=
    funext fun x => funext fun i => (Matrix.mulVec_diagonal ..).symm
  rw [rewrite]
  exact ⟨HolAt.id.linear (Matrix.toLin' _), jac_mulVec_const ..⟩

namespace Room

variable [ArcTheory] [RoomTheory]

public theorem pullG_ident {r : Room} (p : r.Proper s G) (g : Metric) {u : K4} (hu : u ∈ s.U) :
    r.pullG s g u = dilate s.α ((r.len^2)⁻¹ • T.Glide.pull g r.φ) u := by
  change r.norm s • T.Glide.pull g (r.φ ∘ dil s.α) u = _
  rw [T.Glide.pull_comp _ (p.kit.φ_rate.toAdapted.atZ hu) (dil_coord s.α u).1,
    T.Glide.pull, (dil_coord s.α u).2]
  ext i j
  rw [Matrix.smul_apply, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    dilate, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    norm, mul_pow, mul_inv]
  ring

end Room

/-! ## Building a room at the station

Run traceback and retrieve the exact hot jump. Build the room using
the final chart and the mask. We will need the relation between the
actual GA and that jump inside this room.
-/

namespace Receiving

open Anchor (Rack ceiling outWidth)
open Trainer

public structure View [Neutral] (r : Room) (s : Stage) (Λ : K) (ga : Metric)
    (G : Rest) (en : ℝ) (j : Metric) (b : Rack) : Prop where
  rack : b.Valid
  stage : b.stage = s
  axis : b.spot.pJ = r.pJ
  eligible : Eligible s G en
  legal : Neutral.legal s G en .tanner j
  proper : r.Proper s G
  hatched : r.Hatched s b.spine
  lam : G.lam = r.len^2 * Λ
  hot : ∃ g, Anchor.Close (r.X s) (s.fy (s.v 231.92)) ga g ∧
    Set.EqOn (r.pullG s g) (dilate s.α (G.g + j)) s.U

variable [Neutral] {Λ : K} {ga : Metric} {ann : Ann K}

section
variable {b : Rack} {mask : Mask} {k : Anchor.Cut}
  (e : Evidence b .tanner k mask G j)
  (reg : Anchor.Regular b k) (cold : k.cold = ann.gCart)

local notation "S" => b.stage
local notation "r" => Gallery.room b mask ann

include reg

omit [Neutral] in
theorem fits : b.stage.Y ⊆ sleeve k.w :=
  fun _ hy => High.mono hy (reg.narrow.trans (by xpay b.p.weight_pos []))

include e

theorem exact_hot [ArcTheory] [RoomTheory] (built : Gallery.Built b mask ann G) :
    Set.EqOn ((r).pullG S k.hot) (dilate (S).α (G.g + j)) (S).U := by
  intro u hu
  have y : dil (S).α u ∈ (S).Y := hu
  rw [Room.pullG_ident built.proper _ hu]
  have eq : T.Glide.pull k.hot (r).φ (dil (S).α u) =
      T.Glide.pull k.hot (b.via mask) (dil (S).α u) := by
    rw [T.Glide.pull, built.via y, built.jac y]; rfl
  ext i j'
  rw [dilate, Matrix.of_apply, dilate, Matrix.of_apply, Pi.smul_apply, eq,
    ← e.hot (fits reg y)]
  rfl

include cold

theorem seed [PilotTheory] (vb : b.Valid)
    (regular : ann.Regular b.p.seam)
    (xlo : mon (b.p.fy b.p.w)/2 ≤ ann.x b.spot.pJ)
    (xhi : ann.x b.spot.pJ ≤ 2*mon (b.p.fy b.p.w))
    (match_ : Anchor.Match b.p b.spot.pJ ann.toSpine b.spine) :
    Gallery.Seed b mask ann G (fee k) :=
  ⟨vb, e.eligible.trains, e.eligible.bound,
    PilotTheory.roads vb e.wide e.eligible.bound e.guard e.eligible.bound,
    by rw [← cold]; exact e.cold.mono (fits reg),
    regular, xlo, xhi, match_, by
      rw [← cold]
      exact fun X hx => reg.close X (High.mono hx reg.narrow)⟩

end

public theorem find_view [Anchor.Oracle] [Anchor.Laws] [Traceback] [PilotTheory]
    [GalleryTheory] [RoomTheory] [ArcTheory]
    {p : Params} {clk : Clk} {pJ : K}
    (regular : ann.Regular p.seam)
    (xlo : mon (p.fy p.w)/2 ≤ ann.x pJ)
    (xhi : ann.x pJ ≤ 2*mon (p.fy p.w))
    (ready : Anchor.Ready p clk ann.toSpine pJ Λ ga) :
    ∃ r : Room, r.ann = ann ∧ r.pJ = pJ ∧
    ∃ s : Stage, s.toParams = p ∧ s.toClk = clk ∧
    ∃ G en j b, View r s Λ ga G en j b := by
  obtain ⟨b, vb, rfl, rfl, rfl, m, wth, hot, good, close⟩ := ready
  have reg := Anchor.Laws.regular vb good
  obtain ⟨mask, G, j, e⟩ := Traceback.evidence vb good
  have built := GalleryTheory.build (seed e reg rfl vb regular xlo xhi m)
  have hot_spec := exact_hot e reg built
  refine ⟨Gallery.room b mask ann, rfl, rfl, b.stage, rfl, rfl, G, _, j, b, vb, rfl, rfl,
    e.eligible, e.legal,
    built.proper, built.hatched, e.lam, (Anchor.Cut.mk wth Λ ann.gCart hot).hot,
    ?_, hot_spec⟩
  exact fun X hx => close X (High.mono hx (by xpay b.p.weight_pos []))

end Receiving

/-! ## Setting up the bench -/

namespace Bench

open D

local notation "ι" => algebraMap K KC

variable [Trainer.Neutral]

/-- A bench equipped with a room realizing the trained pilot and jump,
with the corresponding quiet weld. -/
public structure Stand {r : Purse} (u : Bench r) (Λ : K) (ga incoming : Metric)
    (G : Rest) (en : ℝ) (j : Metric) (b : Anchor.Rack) : Prop where
  view : Receiving.View u.c.toRoom u.s Λ ga G en j b
  weld : Gallery.Weld u.c.toRoom u.s G r.z.year.junction incoming u.b u.shh

/-- Conditions available from the calendar and station setup. -/
public structure Slotting (r : Purse) (Λ pJ : K) : Prop where
  regular : r.h.ann.Regular (Ride.param r).seam
  xlo : mon ((Ride.param r).fy (Ride.param r).w)/2 ≤ r.h.ann.x pJ
  xhi : r.h.ann.x pJ ≤ 2*mon ((Ride.param r).fy (Ride.param r).w)
  future : r.z.x = (Ride.param r).weight
  advance : (Ride.param r).m.Next r.z.page
  dial : r.z.dial = (Dial.fees false r.y.page r.y.x (Ride.param r).weight).atPrices
  venue (a : Sky) (X : K4) :
    Price ((Ride.param r).fy (0.3 * (Ride.param r).w)) (r.h.level X) →
    r.active.venue a X = (r.h.ann.gCart X).map ι
  lambda : r.active.Λ = (Λ : KC)
  valid : r.Valid

variable {r : Purse} {Λ pJ : K} {ga nextGA : Metric}

omit [Trainer.Neutral] in
theorem weight (h : Slotting r Λ pJ) :
    r.z.year.junction.weight = (Ride.param r).fy (r.z.year.junction.v 240) := by
  change r.z.x * _ = _
  rw [h.future]

/-- Allocate a bench for an incoming wind. -/
public theorem stand [Anchor.Oracle] [Anchor.Laws] [Trainer.Traceback] [Trainer.PilotTheory]
    [GalleryTheory] [RoomTheory] [ArcTheory]
    (h : Slotting r Λ pJ)
    (lead : Wind r.active) (ledger : Ledger)
    (ready : Anchor.Ready (Ride.param r) (r.y.junction r.h.mz)
      r.h.ann.toSpine pJ Λ ga)
    (charged : Anchor.Charged r.z.year.junction r.h.ann Λ nextGA) :
    ∃ u : Bench r, u.pJ = pJ ∧ u.lead = lead ∧ u.ledger = ledger ∧
      ∃ G en j b, u.Stand Λ ga nextGA G en j b := by
  obtain ⟨⟨_, pitch, len, deploy, fold⟩, rfl, rfl, ⟨_, plane, drift, _, P₀, Q⟩,
    rfl, rfl, G, en, j, b, w⟩ :=
    Receiving.find_view h.regular h.xlo h.xhi ready
  obtain ⟨beam, quiet, weld⟩ := GalleryTheory.quiet w.proper w.eligible.trains w.eligible.bound
    h.advance (weight h) charged w.lam.symm
  exact ⟨⟨pitch, len, deploy, fold, lead, ledger, beam, quiet, plane, drift, P₀, Q⟩,
    rfl, rfl, rfl, G, en, j, b, w, weld⟩

namespace Stand

variable {u : Bench r} {b : Anchor.Rack}
  (w : u.Stand Λ ga nextGA G en j b)
  (h : Slotting r Λ u.pJ)
  {P₀ : Plate K}
  (ride : Ride.Admission r u.pJ ga u.lead P₀)

include w h ride

public theorem entry :
    u.Entry :=
  ⟨⟨⟨_, w.view.proper⟩, h.dial, ⟨rfl, rfl, h.future, h.advance⟩⟩,
    h.valid, ride.storm⟩

variable [RoomTheory]

local notation "loc" => (u.s.fy (0.321*u.s.w))
local notation "baseRate" => (u.s.fy (u.s.v 231.94))

omit w h [Trainer.Neutral] [RoomTheory] in
theorem within {X} (top : Price loc (r.h.level X))
    (bottom : Basin.gate u.c ≤ r.h.level X) :
    Price baseRate (u.lead.g 0 X - (ga X).map ι) := by
  have low : r.h.level X ≤ mon (u.s.fy (0.32*u.s.w)) :=
    (Basin.smaller top (ExactPrice.mon _).low (mon_pos _) (by xpay u.s.weight_pos [])).le
  exact ride.anchor X ⟨bottom, low⟩

omit h in
theorem placement (z : X4) (hz : z ∈ u.s.U)
    (top : Price loc (u.c.depth u.s z)) (bottom : Basin.gate u.c ≤ u.c.depth u.s z) :
    Price (u.s.fy (u.s.entry + 100))
      (u.c.pullG u.s (u.lead.g 0) z -
        (dilate u.s.α (G.g + j) z).map ι) := by
  have kit := w.view.proper.kit
  obtain ⟨g, close, eq⟩ := w.view.hot
  rw [← eq hz, Room.pullG, Room.pullG, ← u.c.toPenG_map u.s, ← map_sub]
  have agree := within ride (X := u.c.pen u.s z) top bottom
  have gap := close _ (kit.pen_maps hz)
  have cost : u.s.fy (u.s.v 231.92) ≤ baseRate := by xpay u.s.weight_pos []
  refine (kit.toPenG_price hz ((agree.mono cost).sub_trans ?_)).mono (by xpay u.s.weight_pos [])
  rw [← Matrix.map_sub _ (map_sub ι)]
  exact fun i j => (gap i j).ofK

public theorem ticket [Trainer.Alliance] [RawTheory] [ArcTheory] :
    u.c.Ticket u.s G en j := by
  have e := w.entry h ride
  exact {
    eligible := w.view.eligible
    report := Trainer.Alliance.report w.view.eligible w.view.legal
    currency := e.anchor.currency
    dial := e.anchor.dial
    proper := w.view.proper
    whisper := w.weld.whisper
    lamp := w.weld.lamp
    full := h.valid.active
    blank := h.valid.blank
    silent := h.valid.silent
    venue_eq := h.valid.venue
    lambda_eq := h.valid.lambda
    lambda := by
      rw [w.view.lam, inv_mul_cancel_left₀ (pow_ne_zero _ w.view.proper.len.pos.ne')]
      exact h.lambda
    venue := h.venue
    lead_sym := ride.storm.g_symm
    lead_real := ride.storm.g_real
    lead_price := ride.storm.g_price
    lead_wide := ride.storm.g_joint
    wears := e.lead.wears
    placement := w.placement ride
    entrance := e.entrance
    window := e.window }

end Stand
end Bench

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
