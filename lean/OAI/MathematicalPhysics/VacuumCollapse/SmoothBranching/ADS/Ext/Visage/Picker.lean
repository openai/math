module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Capture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Capsule.Gig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Map
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage.Chord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Venue.OK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BCreditRates

/-!
# Making optical transactions: Picker

Provider of `Visage.Theory`.

The optical dictionary, in the actual era, at poses with tile and
tone clocks still open. Build transaction issuing the desired
trailing response W of one polarity, through high precision on
queried cones.

We carry angular divided-difference (DD) data. The step (Cameo)
makes W match in this sense at noon poses. Iterate on (clipped)
actual DD discrepancy, including tracking eligibility; only need
exact telescoping at sufficiently lit poses. This iteration benefits
from near-lossless sharp width for evaluating DD of W. Final recovery
uses wide-angular estimates (Capsule) and the DD interpolation theorem.

Components:
* session and geometry
* clipping DDs to weft
* stock and earnings (including support)
* DD recursion
* target specification (`Wanted`)
* picking
* recycling responses
* test for heat
* warm and cool transactions
* polynomial targets
* assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- These are internal lemmas towards Visage.Theory. Keep working
-- hypotheses (calculus and assembly assumptions) uniform.

set_option linter.unusedSectionVars false

noncomputable section

section

open ZoomCalc Credit Pass Pen Cameo Ribbon WZ

variable [Request] [Design] [Forecast] [Press] [Chief]
variable [SpotTheory] [DSL.ChartTheory] [ArcTheory] [ElemTheory] [KnotFrame.Theory]
variable [WZ.GigTheory] [Capsule.GigTheory] [KnotTheory] [MapTheory]

section
variable [Zoom] {e : Venue} {r : Tray} {w : e.Wings} {s : Spool} {p : Pos}

/-! ## Session -/

variable {a : Voucher e}

abbrev desk (w : e.Wings) (b : Addr e.y) : Gig e := ⟨w.1, b⟩

abbrev Voucher.gig (a : Voucher e) (w : e.Wings) := desk w (a.addr w)

abbrev Voucher.response (a : Voucher e) (w : e.Wings) (f : Item e.y) :=
  (a.gig w).W f false

/-- Spending a voucher at this booth is safe. -/
structure Sale (a : Voucher e) (w : e.Wings) (s : Spool) : Prop extends a.Good where
  safe : Safe w s a.start

private theorem shaded {x : ℝ} (hx : 0.04 ≤ x) : 0.03 ≤ K.real x :=
  le_trans (by norm_num [map_ofNat]) (K.real_strictMono.monotone hx)

namespace Voucher

theorem keep_lt_draw (a : Voucher e) : a.keep < a.draw := by
  unfold draw; exact lt_add_of_pos_right _ (by norm_num)

theorem draw_lt_pull (a : Voucher e) : a.draw < a.pull :=
  add_lt_add_of_le_of_lt le_rfl (by norm_num)

theorem pull_le_ask (a : Voucher e) : a.pull ≤ a.ask :=
  add_le_add le_rfl (by norm_num)

theorem Good.keep (ha : a.Good) : 0.04 ≤ a.keep :=
  le_trans (by norm_num) ha.glow

theorem Good.draw (ha : a.Good) : 0.04 ≤ a.draw :=
  ha.keep.trans a.keep_lt_draw.le

theorem Good.le_keep (ha : a.Good) : 0.03 ≤ K.real a.keep :=
  shaded ha.keep

theorem Good.value (ha : a.Good) (w : e.Wings) :
    (a.gig w).value a.wage = a.stake := by
  have hs : (a.gig w).a.task.solo ≠ true := ha.solo.trans_ne (by decide)
  rw [Gig.value, ite_eq_right hs, wage, sub_add_cancel]

end Voucher

/-- Region for *exact* telescoping of clipped discrepancies. -/
abbrev Through (w : e.Wings) (s : Spool) := Lit w s 0.03 0.65

theorem Through.noon (d : Through w s p) : Noon w s p :=
  d.mono le_rfl (by norm_num)

theorem noon_lamp (h : Booth r w s) (d : Noon w s p) : Lamp w p :=
  lamp_of_day h.ok h.works (day_of_noon d).glow (day_of_noon d).canvas

theorem noon_bright (d : Noon w s p) : BrightPose w s p :=
  brightPose_of_day (day_of_noon d).glow (day_of_noon d).canvas

theorem Cone.through (h : Booth r w s) {m : K4}
    (c : Cone r e p.1 (actual (e.wing w) p, m)) (d : Lit w s 0.03 0.116 p) :
    Through w s p := by
  have day := d.day ⟨le_rfl, by norm_num⟩
  have big := c.canvas h.works (brightPose_of_day day.glow day.canvas)
  exact ⟨d.glow, .of_le (le_trans (by norm_num) big)⟩

/-! ## Clipping to weft -/

variable {Y Y' : Ripple} {l : Lease} {k : Rate e.y} {lo hi : ℝ}

abbrev DD := Framelet → Fiber

/-- Clipped angular divided differences. -/
abbrev strip (w : e.Wings) (s : Spool) (lo hi : ℝ) (Y : Ripple) (d : Framelet) : Fiber :=
  clip w s lo hi (tape w Y d)

theorem tip_le (y : Year) : Gig.tip y ≤ toll y := by yearprice []

theorem veil_price (h : Booth r w s) (lo hi p) :
    Price 0 (veil w s lo hi p : KC) :=
  ((h.toLoom.veilPaint lo hi).price p).ofK

theorem clip_price (h : Booth r w s) (hl : 0.04 ≤ lo) (hh : lo < hi)
    {f : Fiber} {q : ℝ} (hp : ∀ θ p, Noon w s p → Price q (f θ p)) :
    Price q (clip w s lo hi f) := by
  intro θ p
  rw [clip]
  by_cases hv : veil w s lo hi p = 0
  · rw [hv, KC.ofK_zero, zero_mul]; exact .zero
  simpa only [zero_add] using (veil_price h lo hi p).mul (hp _ _ (veil_noon hh hl hv))

/-- Width etc. for all samples needed to build angular DDs. -/
def Snaps (w : e.Wings) (s : Spool) (l : Lease) (k : Rate e.y) (Y : Ripple) : Prop :=
  ∀ ξ : KnotFrame.Y, Price (e.y.pen w.1 700000) ξ → Crop w s l k (shoot w Y ξ)

theorem Snaps.weft (h : Booth r w s)
    (hl : l.Good e.y e.j) (safe : Safe w s l)
    (hy : Snaps w s l k Y) (gl : 0.04 ≤ lo) (gh : lo < hi) (d : Framelet) :
    Weft w s (K.real lo) 0.615 l k (strip w s lo hi Y d) := by
  let f i := clip w s lo hi (shoot w Y (sampleAng w d i))
  let a i : KC := d.scale (grain e.y) i
  have eqn : strip w s lo hi Y d = ∑ i, a i • f i := by
    funext θ p
    simp only [strip, f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, clip, tape_eq, KC.smul_def]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ (a i) _
  rw [eqn]
  exact Weft.sum h.ok.badge.good.disjoint fun i _ =>
    ((hy _ (sampleAng_tiny w h.ok d i)).weft h.toLoom hl.range safe gl gh).smul (a i)

theorem snaps_of_silk (h : Booth r w s) {b : Addr e.y} {q : ℝ}
    (hy : (desk w b).Silk l k q Y) (hr : Gig.Reflected e Y Y')
    {l' : Lease} (hl' : l'.Good e.y e.j) (bumpEq : l' = bump l (toll e.y)) :
    Snaps w s l' k Y := by
  subst l'
  intro ξ hξ
  exact h.crop hy hr.jump hl' (widens_bump _ (toll_bounds _).1)
    (add_le_add_right (tip_le _) _) (add_le_add_right (tip_le _) _)
    (hξ.mono (by yearprice [])) (fun _ d => (noon_lamp h d).send_price hξ)

/-! ## Stock

For the many transactions we track common eligibility and support
information, and specialize the gig results.
-/

structure Stock (w : e.Wings) (s : Spool) (b : Addr e.y) (l : Lease) (q : ℝ)
    (g : K) (f : Item e.y) : Prop where
  play : (desk w b).Play l q f
  mirror : f.Mirror e.group
  housed : Housed w s g 0.116 f
  glow : 0.03 ≤ g
  wing : b.wing = w.2

variable {b : Addr e.y} {q : ℝ} {g : K} {f f' : Item e.y}

namespace Stock

variable (m : Stock w s b l q g f)
include m

theorem add (m' : Stock w s b l q g f') :
    Stock w s b l q g (f + f') :=
  ⟨m.play.add m'.play, m.mirror.add m'.mirror, m.housed.add m'.housed, m.glow, m.wing⟩

theorem success : (desk w b).Success l q f :=
  m.play.success

theorem single (neg) : (desk w b).Single l q f neg :=
  m.success.single neg

theorem reflected (neg) : Gig.Reflected e ((desk w b).W f neg) ((desk w b).W f (!neg)) :=
  (m.success.mirror m.mirror neg).W

theorem valid : (desk w b).Valid f :=
  m.play.valid

theorem snaps (h : Booth r w s) {l' : Lease}
    (hl' : l'.Good e.y e.j) (bumpEq : l' = bump l (toll e.y)) :
    Snaps w s l' ((desk w b).charge false) ((desk w b).W f false) :=
  snaps_of_silk h (m.single false).W (m.reflected false) hl' bumpEq

theorem angles (h : Booth r w s) (d : Noon w s p) (θ) :
    (∀ neg, Broad w ((desk w b).W f neg) θ p ((desk w b).value q - Gig.fee e.y)) ∧
    ((desk w b).hot → Broad w ((desk w b).Z f) θ p (2 * (desk w b).value q - Gig.fee e.y)) :=
  let L := noon_lamp h d
  Capsule.GigTheory.angles m.play p.1 θ (fun _ => hand w p)
    (i := w.2) (a := p.2.2) (d := Pi.single 0 1) L.place L.band L.test

theorem glowing : 0.022 ≤ g := le_trans (by norm_num) m.glow

theorem covered (h : Booth r w s) {neg v θ t x}
    (hc : ((desk w b).slip f neg v θ t).covered x) :
    Touch w s g 0.116 v x (t 0) :=
  (h.touch_covered (h.ok.snap_built w v).spotAPI m.glowing
    (show (0.062 : K) ≤ 0.116 by norm_num) rfl m.wing rfl (fun i => m.housed i neg)
    hc).mono le_rfl (by norm_num)

theorem touch (h : Booth r w s) {neg v θ t z} (hz : z ∈ zone)
    (hn : (desk w b).W f neg v θ t z ≠ 0) :
    Touch w s g 0.116 v z.1 (t 0) :=
  m.covered h ((m.single neg).covered _ _ _ _ hz hn)

/-- DD support in the through region. -/
theorem support (h : Booth r w s) (th : Through w s p) {neg d θ}
    (hn : tape w ((desk w b).W f neg) d θ p ≠ 0) :
    Lit w s g 0.65 p := by
  by_contra hx
  apply hn
  rw [← tape_zero w d θ p]
  refine (noon_lamp h th.noon).tape_congr h.ok (fun u hu => ?_) d
  by_contra nz
  have touch : Touch w s g 0.116 p.1 (actual (e.wing w) p) (hand w p) :=
    m.touch h hu nz
  have high : Lit w s g 0.116 p :=
    h.touched m.glowing (by norm_num) touch (h.on (day_of_noon th.noon)) rfl
      (show IntK (hand w p - hand w p) from by rw [sub_self]; exact .zero)
  exact hx ⟨high.glow, th.canvas⟩

theorem dark (h : Booth r w s) (v j neg) :
    e.Dark w v {x | (v, x) ∉ r.safe} (f j neg) :=
  h.dark m.glowing (by norm_num) (m.housed _ _) (fun _ hs hn => hn hs)

end Stock

/-- Spending within budget with stencil savings. -/
structure Earned (a : Voucher e) (w : e.Wings) (s : Spool) (f : Item e.y) : Prop
    extends Stock w s (a.addr w) a.finish a.wage (K.real a.keep) f where
  vac (neg v θ t x) : Price a.silence ((a.gig w).Vac f neg v θ t x)
  bare (neg v θ t z) : z ∈ zone → Price a.silence ((a.gig w).Bare f neg v θ t z)

namespace Earned

variable (m : Earned a w s f)
include m

theorem add (m' : Earned a w s f') : Earned a w s (f + f') where
  toStock := m.toStock.add m'.toStock
  vac neg v θ t x := by
    rw [m.valid.vac_add m'.valid]
    exact (m.vac neg v θ t x).add (m'.vac neg v θ t x)
  bare neg v θ t z hz := by
    rw [m.valid.bare_add m'.valid _ _ _ _ _ hz]
    exact (m.bare neg v θ t z hz).add (m'.bare neg v θ t z hz)

theorem add_tape (m' : Earned a w s f') (h : Booth r w s) (hp : Noon w s p) (d θ) :
    tape w (a.response w (f + f')) d θ p =
      tape w (a.response w f) d θ p + tape w (a.response w f') d θ p := by
  rw [← tape_add]
  exact (noon_lamp h hp).tape_congr h.ok
    (fun _ hu => m.valid.W_add m'.valid _ _ _ _ _ hu) d

theorem broad (h : Booth r w s) (ha : a.Good) (d : Noon w s p) (θ) :
    Broad w (a.response w f) θ p a.floor := by
  apply ((m.angles h d θ).1 false).lower
  rw [ha.value]
  yearprice []

end Earned

/-! ## DD recursion

At index n, DD data D, price rank n. Capture with a tick gain.
Pass on the discrepancy D − DD(W), clipped. The clip step gives
a new threshold still above keep. We can go from index 0 through
`cycles`, inclusive (capture once more at the terminal index;
our precision goal for this recursion is just the terminal rank).
-/

structure SlipDD (a : Voucher e) (w : e.Wings) (s : Spool)
    (n : ℕ) (hi : ℝ) (D : DD) : Prop where
  high : a.keep < hi
  weft (d) : Weft w s (K.real hi) 0.615 (a.step n) (a.rate w) (D d)
  pay : Price (a.rank n) D

structure Filled (a : Voucher e) (w : e.Wings) (s : Spool)
    (D : DD) (f : Item e.y) : Prop extends Earned a w s f where
  focus (d θ p) : Through w s p →
    Price (a.rank cycles) (tape w (a.response w f) d θ p - D d θ p)

/-- One capture and what it lets us credit. -/
structure Stamp (a : Voucher e) (w : e.Wings) (s : Spool)
    (n : ℕ) (hi : ℝ) (D : DD) (f : Item e.y) : Prop where
  stock : Stock w s (a.addr w) (a.step n) (a.rank n - 24 * e.y.p e.j) (K.real hi) f
  earned : Earned a w s f
  focus (d θ p) : Noon w s p →
    Price (a.rank n + e.y.x) (tape w (a.response w f) d θ p - D d θ p)

variable {n : ℕ} {D : DD}

theorem SlipDD.stamp (h : Booth r w s) (ha : Sale a w s) (hn : n ≤ cycles)
    (m : SlipDD a w s n hi D) :
    ∃ f, Stamp a w s n hi D f := by
  have hl := K.real_strictMono.monotone m.high.le
  have gh := ha.le_keep.trans hl
  obtain ⟨f, A⟩ := MapTheory.capture h.ok h.tray h.works
    (a := a.addr w) rfl ha.solo (ha.step hn) gh m.weft m.pay
  have hou : Housed w s (K.real hi) 0.116 f := A.housed.mono le_rfl (by norm_num)
  refine ⟨f, ⟨A.play, A.mirror, hou, gh, rfl⟩, ?_, A.focus⟩
  have hp := a.stake_le_rank n
  have el := (A.play.eligible.budget (sub_le_sub hp le_rfl)).widen (a.step_finish hn)
  exact ⟨⟨⟨h.ok, w.1.property, ha.finish, el⟩, A.mirror, hou.mono hl le_rfl, ha.le_keep, rfl⟩,
    fun neg v θ t x => (A.vac neg v θ t x).mono (add_le_add hp le_rfl),
    fun neg v θ t z hz => (A.bare neg v θ t z hz).mono (add_le_add hp le_rfl)⟩

theorem clip_sub (w : e.Wings) (s : Spool) (lo hi) (f g : Fiber) :
    clip w s lo hi (f - g) = clip w s lo hi f - clip w s lo hi g :=
  funext fun θ => funext fun p => mul_sub _ (f θ p) (g θ p)

/-- Reissue a discrepancy. -/
theorem SlipDD.reissue (h : Booth r w s) (ha : Sale a w s) (hn : n < cycles)
    (m : SlipDD a w s n hi D) (A : Stamp a w s n hi D f) :
    ∃ lo D', SlipDD a w s (n + 1) lo D' ∧
      ∀ d θ p, Through w s p → D' d θ p = D d θ p - tape w (a.response w f) d θ p := by
  obtain ⟨lo, hl, hh⟩ := exists_between m.high
  have gl := ha.toGood.keep.trans hl.le
  let W := tape w (a.response w f)
  refine ⟨lo, fun d => clip w s lo hi (D d - W d), ⟨hl, fun d => ?_, ?_⟩, ?_⟩
  · have ok := ha.step hn
    have re := ((m.weft d).widen (a.step_widens n)).reclip h.toLoom ok.range hh
    have sn := A.stock.snaps h ok (a.step_succ n)
    rw [clip_sub]
    exact re.sub h.ok.badge.good.disjoint (sn.weft h ok ha.safe gl hh d)
  · intro d
    refine clip_price h gl hh (fun θ p hp => ?_)
    rw [a.rank_succ, Pi.sub_apply, Pi.sub_apply, ← neg_sub]
    exact (A.focus d θ p hp).neg
  · intro d θ p th
    by_cases lit : Lit w s (K.real hi) 0.65 p
    · exact clip_eq hh lit (D d - W d) θ
    have ed : D d θ p = 0 :=
      not_ne_iff.mp fun nz => lit ⟨((m.weft d).shade _ _ nz).glow, th.canvas⟩
    have ew : W d θ p = 0 :=
      not_ne_iff.mp fun nz => lit (A.stock.support h th nz)
    change clip w s lo hi (D d - W d) θ p = D d θ p - W d θ p
    rw [clip, Pi.sub_apply, Pi.sub_apply, ed, ew, sub_self, mul_zero]

theorem SlipDD.fill (h : Booth r w s) (ha : Sale a w s) (hn : n ≤ cycles)
    (m : SlipDD a w s n hi D) :
    ∃ f, Filled a w s D f := by
  induction hn using Nat.decreasingInduction generalizing D hi with
  | self =>
    obtain ⟨f, A⟩ := m.stamp h ha le_rfl
    exact ⟨f, A.earned, fun d θ p th =>
      (A.focus d θ p th.noon).mono (le_add_of_nonneg_right e.y.pos.le)⟩
  | of_succ n hn ih =>
    obtain ⟨f, A⟩ := m.stamp h ha hn.le
    obtain ⟨_, _, m', telescope⟩ := m.reissue h ha hn A
    obtain ⟨f', B⟩ := ih m'
    refine ⟨f' + f, B.toEarned.add A.earned, fun d θ p th => ?_⟩
    rw [B.add_tape A.earned h th.noon]
    have ok := B.focus d θ p th
    rwa [telescope d θ p th, sub_sub_eq_add_sub] at ok

/-! ## Desired response and recovery -/

abbrev Voucher.slip (a : Voucher e) (w : e.Wings) (s : Spool) : Ripple → DD :=
  strip w s a.draw a.pull

abbrev Voucher.tint (a : Voucher e) (w : e.Wings) (s : Spool) (p : Pos) : KC :=
  veil w s a.draw a.pull p

/-- Eligibility of a desired response Y.

* clipped DD response can be used to make the initial slip;
* large aperture;
* on queried cones, either there is a bright-enough pose here,
  or the target is already tiny.
-/
structure Wanted (r : Tray) (a : Voucher e) (w : e.Wings) (s : Spool)
    (Y : Ripple) : Prop where
  tile (v θ z) : z ∈ zone → PeriodicZ (fun t => Y v θ t z)
  weft (d) : Weft w s (K.real a.draw) 0.615 a.start (a.rate w) (a.slip w s Y d)
  broad (θ p) : Noon w s p → Broad w Y θ p a.stake
  shadow (v θ t z) : Cone r e v z →
    ¬ Touch w s (K.real a.ask) 0.116 v z.1 (t 0) →
    Price a.goal (Y v θ t z)

/-- W paid the desired Y, to high precision at queries. -/
structure Settled (r : Tray) (a : Voucher e) (w : e.Wings) (s : Spool)
    (Y : Ripple) (f : Item e.y) : Prop extends Earned a w s f where
  matchCone (v θ t z) : Cone r e v z →
    Price a.goal (a.response w f v θ t z - Y v θ t z)

theorem Voucher.tint_price (a : Voucher e) (h : Booth r w s) (p) :
    Price 0 (a.tint w s p) :=
  veil_price h _ _ p

theorem Voucher.tint_one (a : Voucher e)
    (d : Lit w s (K.real a.ask) 0.116 p) (th : Through w s p) :
    a.tint w s p = 1 := by
  have dp := d.mono (K.real_strictMono.monotone a.pull_le_ask) le_rfl
  rw [tint, veil_hi a.draw_lt_pull ⟨dp.glow, th.canvas⟩, KC.ofK_one]

theorem tile_eq {F : Clock Tone.Tick → KC} (h : PeriodicZ F)
    {t : Clock Tone.Tick} {a : K} (ht : IntK (t 0 - a)) :
    F t = F (fun _ => a) := by
  have i : CartInt (t - fun _ => a) :=
    cartInt_pi.mpr fun j => by rw [Subsingleton.elim j 0]; exact cartInt_k.mpr ht
  simpa only [add_sub_cancel] using h (fun _ => a) _ i

namespace Wanted

variable (h : Booth r w s) (ha : Sale a w s) (M : Wanted r a w s Y)
include h ha M

theorem slip : SlipDD a w s 0 a.draw (a.slip w s Y) where
  high := a.keep_lt_draw
  weft d := by rw [a.step_zero]; exact M.weft d
  pay := by
    rw [a.rank_zero]
    intro d
    exact clip_price h ha.toGood.draw a.draw_lt_pull fun θ _ u =>
      (noon_lamp h u).tape_price h.ok (M.broad θ _ u) d

theorem recover (A : Filled a w s (a.slip w s Y) f)
    (θ t) {u : K4} (c : Cone r e p.1 (actual (e.wing w) p, u))
    (th : Through w s p) (ht : IntK (t 0 - hand w p)) :
    let z := (actual (e.wing w) p, u)
    Price a.goal (a.response w f p.1 θ t z - a.tint w s p * Y p.1 θ t z) := by
  let F := a.response w f - a.tint w s p • Y
  have bw := A.broad h ha.toGood th.noon θ
  have by' := (M.broad θ _ th.noon).lower a.floor_le
  have bf : Broad w F θ p a.floor :=
    bw.minus (by'.cmul (a.tint_price h p))
  have hf (d) : Price (a.rank cycles) (tape w F d θ p) := by
    unfold F
    rw [tape_sub, tape_smul]
    exact A.focus d θ p th
  have lamp := noon_lamp h th.noon
  have mem := c.mem_lamp h.works (noon_bright th.noon)
  dsimp only [Voucher.response, Voucher.gig]
  rw [tile_eq (M.tile _ θ _ c.mem_zone) ht,
    tile_eq ((A.single false).W.tile _ θ _ c.mem_zone) ht]
  exact a.recover h.ok lamp bf hf mem c.null

theorem settle (A : Filled a w s (a.slip w s Y) f) : Settled r a w s Y f := by
  refine ⟨A.toEarned, ?_⟩
  rintro v θ t ⟨x, u⟩ c
  by_cases ask : Touch w s (K.real a.ask) 0.116 v x (t 0)
  · obtain ⟨_, _, rfl, ht, lit⟩ := ask
    have lt : a.keep ≤ a.ask :=
      (a.keep_lt_draw.trans a.draw_lt_pull).le.trans a.pull_le_ask
    have weak := ha.le_keep.trans (K.real_strictMono.monotone lt)
    have th := c.through h (lit.mono weak le_rfl)
    simpa only [a.tint_one lit th, one_mul] using M.recover h ha A θ t c th ht
  have tiny := M.shadow v θ t _ c ask
  refine Price.sub ?_ tiny
  by_cases nz : a.response w f v θ t (x, u) = 0
  · rw [nz]; exact .zero
  have reach : Touch w s (K.real a.keep) 0.116 v x (t 0) :=
    A.touch h c.mem_zone nz
  obtain ⟨j, k, rfl, ht, lit⟩ := reach
  have th := c.through h (lit.mono ha.le_keep le_rfl)
  have m := M.recover h ha A θ t c th ht
  have v := ((a.tint_price h (v, j, k)).mul tiny).mono (zero_add _).ge
  simpa only [sub_add_cancel] using m.add v

/-- Pick the transaction matching Y. -/
theorem pick : ∃ f, Settled r a w s Y f :=
  let ⟨f, A⟩ := (M.slip h ha).fill h ha (Nat.zero_le _)
  ⟨f, M.settle h ha A⟩

end Wanted

/-! ## Target operations -/

namespace Wanted

theorem add (h : Booth r w s)
    (M : Wanted r a w s Y) (N : Wanted r a w s Y') :
    Wanted r a w s (Y + Y') where
  tile v θ z hz t n hn := congrArg₂ (· + ·) (M.tile v θ z hz t n hn) (N.tile v θ z hz t n hn)
  weft d := by
    have eqn : a.slip w s (Y + Y') d = a.slip w s Y d + a.slip w s Y' d := by
      funext θ p
      simp only [Voucher.slip, strip, clip, Pi.add_apply, tape_add, mul_add]
    rw [eqn]
    exact (M.weft d).add h.ok.badge.good.disjoint (N.weft d)
  broad θ p d := (M.broad θ p d).plus (N.broad θ p d)
  shadow v θ t z c n := (M.shadow v θ t z c n).add (N.shadow v θ t z c n)

theorem smul (M : Wanted r a w s Y) {x : KC} (hx : Price 0 x) :
    Wanted r a w s (x • Y) where
  tile v θ z hz t n hn := congrArg (x * ·) (M.tile v θ z hz t n hn)
  weft d := by
    have eqn : a.slip w s (x • Y) d = x • a.slip w s Y d := by
      funext θ p
      simp only [Voucher.slip, strip, clip, Pi.smul_apply, smul_eq_mul, tape_smul]
      rw [mul_left_comm]
    rw [eqn]
    exact (M.weft d).smul x
  broad θ p d := (M.broad θ p d).cmul hx
  shadow v θ t z c n := (hx.mul (M.shadow v θ t z c n)).mono (zero_add _).ge

theorem neg (M : Wanted r a w s Y) : Wanted r a w s (-Y) := by
  simpa using M.smul (.neg .one)

theorem half (M : Wanted r a w s Y) : Wanted r a w s ((2 : KC)⁻¹ • Y) := by
  apply M.smul; zprice []

theorem sub (h : Booth r w s)
    (M : Wanted r a w s Y) (N : Wanted r a w s Y') :
    Wanted r a w s (Y - Y') := by
  rw [sub_eq_add_neg]; exact M.add h N.neg

end Wanted

theorem Snaps.slip (h : Booth r w s) (ha : Sale a w s)
    (M : Snaps w s a.start (a.rate w) Y) (d) :
    Weft w s (K.real a.draw) 0.615 a.start (a.rate w) (a.slip w s Y d) :=
  M.weft h ha.start ha.safe ha.toGood.draw a.draw_lt_pull d

/-! ## Calling again after an earned heat transaction

We can feed Z back as part of a new target: all we need of support
is high price off coverage, and width works just as for W. We also
give some consequences for applying the aiming flux theorem to
that heat transaction.
-/

theorem Stock.want (h : Booth r w s) (ha : Sale a w s)
    (m : Stock w s b l q g f)
    (hg : K.real a.ask ≤ g)
    (hr : a.rate w = (desk w b).charge false)
    (hb : a.start = bump l (toll e.y))
    (hp : a.stake ≤ (desk w b).value q - Gig.fee e.y) :
    Wanted r a w s ((desk w b).W f false) where
  tile := (m.single false).W.tile
  weft := Snaps.slip h ha (hr ▸ m.snaps h ha.start hb)
  broad θ _ d := ((m.angles h d θ).1 false).lower hp
  shadow v θ t z c n := by
    have z0 : (desk w b).W f false v θ t z = 0 :=
      not_ne_iff.mp fun nz => n ((m.touch h c.mem_zone nz).mono hg le_rfl)
    rw [z0]; exact .zero

namespace Earned

variable (ha : a.Good) (ht : (a.gig w).hot) (m : Earned a w s f)
include ht m

theorem hot : (a.gig w).Heat a.finish a.wage f :=
  m.success.heat ht

theorem reflectZ : Gig.Reflected e ((a.gig w).Z f) ((a.gig w).Z f) :=
  (m.hot ht).mirror m.mirror

include ha

theorem boost (v) : (a.gig w).Boost a.wage f (expanse e.y 179) v := by
  apply m.success.boost ht
  intro neg θ t x
  rw [ha.value]
  exact m.vac neg v θ t x

theorem feedback (neg v θ t z) (hz : z ∈ zone) :
    Price a.goal (((a.gig w).tremor f v).tileW neg (θ, t, z) - (a.gig w).W f neg v θ t z) := by
  apply ((m.boost ha ht v).feedback neg θ t z hz).mono
  rw [ha.value]
  yearprice []

theorem wantZ (h : Booth r w s) {a' : Voucher e} (ha' : Sale a' w s)
    (hg : a'.ask ≤ a.keep)
    (hr : a'.rate w = 0)
    (hb : a'.start = bump a.finish (toll e.y))
    (hp : a'.stake ≤ 2 * a.stake - Gig.fee e.y) :
    Wanted r a' w s ((a.gig w).Z f) where
  tile := (m.hot ht).Z.tile
  weft := Snaps.slip h ha' (hr ▸ snaps_of_silk h (m.hot ht).Z (m.reflectZ ht) ha'.start hb)
  broad θ _ d := ((m.angles h d θ).2 ht).lower (by rwa [ha.value])
  shadow v θ t z c n := by
    have gl := K.real_strictMono.monotone hg
    apply ((m.boost ha ht v).off false θ t z c.mem_zone
      (fun hc => n ((m.covered h hc).mono gl le_rfl))).mono
    rw [ha.value]
    yearprice [hp]

theorem viaTrace (v neg θ t) {S : Set (K4 × K4)} (hs : S ⊆ zone) :
    Tuneup.ViaTrace (e.nom v) S a.goal (Tone.crude e.y)
      (fun z => ((a.gig w).tremor f v).tileW neg (θ, t, z)) := by
  have H : (a.gig w).Single _ _ f neg := m.single neg
  refine ⟨(a.gig w).V f neg v θ t, fun z h => ⟨H.euler v θ t z (hs h), ?_, ?_⟩⟩
  · apply (H.V.well.hol (v, θ, t, z) ⟨trivial, trivial, trivial, hs h⟩).comp
      (.pair (.const v) (.pair (.const θ) (.pair (.const t) .id)))
    intro z' hz'
    exact High.pair (mem_disc_self ..) (.pair (mem_disc_self ..)
      (.pair (mem_disc_self ..) (High.mono hz' (by yearprice []))))
  · have d := (m.feedback ha ht neg v θ t z (hs h)).add
      ((m.bare neg v θ t z (hs h)).mono a.goal_le_silence)
    rw [H.trace _ _ _ _ (hs h), add_sub_assoc, add_comm ((a.gig w).Bare ..),
       ← sub_sub, sub_add_cancel] at d
    exact d

end Earned

/-! ## Slow means -/

open scoped ComplexConjugate

theorem lifts_view {j : Gig e} (hy : j.Silk l k q Y) (v) {z} (hz : z ∈ zone) :
    Lifts (Function.uncurry (view Y v z)) :=
  hy.well.lifts.comp (.pair (.const v) (.pair (.fst .id) (.pair (.snd .id) (.const z))))
    (fun _ _ => ⟨trivial, trivial, trivial, hz⟩)

theorem Stock.paired (m : Stock w s b l q g f) (v) {z} (hz : z ∈ zone) :
    Paired (view ((desk w b).W f false) v z) (view ((desk w b).W f true) v z) :=
  ⟨lifts_view (m.single false).W v hz, lifts_view (m.single true).W v hz,
    fun θ t => (m.reflected false).star v θ t z hz⟩

theorem Stock.item (m : Stock w s b l q g f) (cold : ¬(desk w b).hot)
    (v z) (hz : z ∈ zone) :
    ((desk w b).item f).2 v z =
      calm (view ((desk w b).W f false) v z) + calm (view ((desk w b).W f true) v z) :=
  m.success.itemH cold v z hz

namespace Earned

variable (m : Earned a w s f)
include m

theorem pairedZ (ht : (a.gig w).hot) (v) {z} (hz : z ∈ zone) :
    Paired (view ((a.gig w).Z f) v z) (view ((a.gig w).Z f) v z) :=
  let l := lifts_view (m.hot ht).Z v hz
  ⟨l, l, fun θ t => (m.reflectZ ht).star v θ t z hz⟩

theorem itemZ (ht : (a.gig w).hot) (v z) (hz : z ∈ zone) :
    ((a.gig w).item f).2 v z =
      calm (view ((a.gig w).Z f) v z) + ((a.gig w).tremor f v).flux z :=
  (m.hot ht).flux v z hz

theorem physical [GenericTheory] [IntegrationTheory] (cold : ¬(a.gig w).hot) (v x) :
    Price a.goal (((a.gig w).item f).1 v x) := by
  have p (neg) : Price a.silence (calm fun θ t => (a.gig w).Vac f neg v θ t x) := by
    apply calm_price _ (fun θ t => m.vac neg v θ t x)
    exact (LiftsOn.pair (.const v) (.pair (.fst .id) (.pair (.snd .id) (.const x)))).post
      (m.single neg).vac.uniform.lifts
  rw [m.success.itemE cold]
  exact ((p false).add (p true)).mono a.goal_le_silence

end Earned

end

section
variable [Zoom] {e : Venue} {r : Tray} {w : e.Wings} {s : Spool} {p : Pos}

/-! ## Test for heat

Suppose now we spend a heat voucher on matching the heat line.
We can apply the encounter test. This is where we use the lit query
conditions.
-/

open scoped ComplexConjugate

private theorem restrict_budget {X R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]
    {w w' p p' : ℝ} {A B : Set X} {f : X → KC} (h : Tone.Budget w p A f)
    (hw : w ≤ w') (hp : p' ≤ p) (hs : B ⊆ A) :
    Tone.Budget w' p' B f :=
  ⟨⟨h.well.lifts.mono hs, fun x hx => (h.well.hol x (hs hx)).mono (disc_anti hw)⟩,
    fun x hx => (h.price x (hs hx)).mono hp⟩

private theorem restrict_regular {w w' p p' : ℝ} {A B : Avg.Port}
    {T : Tone.Tremor} (h : T.Regular w p A)
    (hw : w ≤ w') (hp : p' ≤ p) (hs : B ⊆ A) :
    T.Regular w' p' B where
  tileW σ := restrict_budget (h.tileW σ) hw hp (fun _ x => ⟨x.1, hs x.2⟩)
  tileG σ := restrict_budget (h.tileG σ) hw hp (fun _ x => ⟨x.1, hs x.2⟩)
  toneG σ := restrict_budget (h.toneG σ) hw hp (fun _ x => hs x)
  mean σ θ z hz := h.mean σ θ z (hs hz)

variable {i : Fin e.y.steps} {d : ℝ} {air : K → Set K4} {g : Tuneup}
variable {v : K} {z : K4 × K4}

theorem Coupled.gigQ (G : Coupled r i d w s g) (v) :
    g.D.Q (eye v) = Gig.Q e v :=
  G.Q v

theorem Coupled.extend (G : Coupled r i d w s g) (c : Cone r e v z) {z'}
    (h : z' ∈ Tone.nearCone (Tone.room e.y e.j) (g.D.Q (eye v)) z) :
    Cone r e v z' := by
  rw [G.gigQ] at h
  exact c.extend h.1 ((KC.ofK_eq_zero _).mp h.2)

theorem Cone.room (c : Cone r e v z) : disc (Tone.room e.y e.j) z ⊆ zone := by
  intro z' hz'
  have t := c.exactPrice.add (High.snd hz' |>.mono (by yearprice []))
  rwa [Prod.snd_sub, add_sub_cancel] at t

namespace Settled

variable {f : Item e.y} (G : Coupled r i d w s g) (ha : (heat e i d air).Good)
variable (m : Settled r (heat e i d air) w s (g.line (some false)) f)
include G ha m

local notation "H" => heat e i d air
local notation "stove" => Voucher.gig H w

theorem regular (c : Cone r e v z) :
    ((stove).tremor f v).Regular (Tone.crude e.y) (g.D.d / 2 - Tone.crude e.y)
      (disc (Tone.room e.y e.j) z) := by
  refine restrict_regular ((m.hot rfl).regular v) (by yearprice []) ?_ c.room
  rw [ha.value, G.opt.d_eq]
  change _ ≤ d / 2 - expanse e.y 151 - _
  yearprice []

theorem matched (c : Cone r e v z) (neg θ t) :
    Price (H).goal (((stove).tremor f v).tileW neg (θ, t, z) - g.line (some neg) v θ t z) := by
  have fb := m.feedback ha rfl neg v θ t z c.mem_zone
  suffices h : Price (H).goal ((stove).W f neg v θ t z - g.line (some neg) v θ t z) by
    simpa only [sub_add_sub_cancel] using fb.add h
  have p : Price (H).goal ((stove).W f false v θ t z - g.line (some false) v θ t z) :=
    m.matchCone v θ t z c
  cases neg with
  | false => exact p
  | true =>
    have q := p.conj
    rwa [map_sub, (m.reflected false).star v θ t z c.mem_zone, ← G.typed.conjugate] at q

omit ha
variable {x : K4} {P : KV 3}

local notation "point" => (x, ray e v x P)

theorem tone (c : Cone r e v point) (l : LitQuery e w g.D g.win v x P) :
    Tone.ToneOK e.y e.j e.badge (tag i w) g.scale g.D (eye v) point
      ((stove).tremor f v).toneW ((stove).tremor f v).toneG where
  speed := l.speed
  solves neg := by rw [G.gigQ]; exact (m.hot rfl).solves v neg point c.mem_zone
  strip neg := by
    change Tone.ToneStrip _ (g.scene v) ..
    rw [G.scene]
    exact (m.hot rfl).strip v neg point c.mem_zone

theorem tile (c : Cone r e v point) (l : LitQuery e w g.D g.win v x P) :
    Tone.TileOK e.y e.j g.D (eye v) point ((stove).tremor f v) (g.win v) := by
  cases tiled : (e.gear w.1).tiled with
  | false =>
    obtain ⟨a, b⟩ := G.opt.untiled tiled
    exact .inl ⟨by rw [a]; exact fun _ _ => rfl, by rw [b]; rfl⟩
  | true =>
    have marked : Stave.Bright ((e.mast w.1 v).mark x) := by
      rw [l.mark tiled]
      exact Stave.bright_one
    obtain ⟨φ, hp⟩ := ((m.play.ok.active w).mast.legal (eye v)).phase marked
    let p : Tone.Pulse := ⟨(e.gear w.1).pitch, φ⟩
    obtain ⟨fit, win⟩ := l.pulse tiled φ hp
    refine .inr ⟨p, fit, win, fun neg θ => ?_⟩
    have due : Tone.room e.y e.j ≤ p.room := by
      have low : e.y.aim e.j 900000 ≤ p.pitch := fit.pitch.1
      yearprice [low]
    have gap : (e.gear w.1).b ≤ p.room :=
      le_trans (show e.y.charge ≤ _ by yearprice []) due
    rw [G.gigQ]
    refine (m.hot rfl).tile v neg θ _ φ c.mem_zone fit.hol
      (fun _ hz => (hp.2 _ (disc_anti gap hz)).1) (fun q hq => ?_)
    have h : q ∈ disc (Tone.room e.y e.j) point := disc_anti due hq.1
    exact ⟨_, fun _ hz => l.lamp tiled _ (disc_subset h hz)⟩

include ha

theorem test (hr : r.OK e) (q : ((v, x), P) ∈ r.query) :
    g.Test e.y e.j e.badge (tag i w) v point ((stove).tremor f v) (H).goal :=
  have c := Cone.center hr q
  ⟨m.regular G ha c,
    fun live => m.tone G c (G.opt.query q live),
    fun live => m.tile G c (G.opt.query q live),
    fun neg θ t => by
      rw [G.scene]
      exact m.viaTrace ha rfl v neg θ t c.room,
    fun neg θ t _ hz => m.matched G ha (G.extend c hz) neg θ t⟩

end Settled
end

variable [GenericTheory] [IntegrationTheory]

section
variable [Zoom] {e : Venue} {r : Tray} {w : e.Wings} {s : Spool} {p : Pos}

variable {i : Fin e.y.steps} {d : ℝ} {air : K → Set K4} {g : Tuneup} {m : Dye}

/-! ## Preparing the vouchers -/

/-- Space for a warm call. -/
structure Berth (r : Tray) (e : Venue) (i : Fin e.y.steps)
    (air : K → Set K4) : Prop where
  good : (warm e i air).Good e.y e.j
  room (v x) : (v, x) ∈ r.safe → x ∈ air v

namespace Berth

theorem both (h : Booth r w s) (B : Berth r e i air) (dn : Noon w s p) :
    center (e.wing w) p ∈ air p.1 ∧ actual (e.wing w) p ∈ air p.1 :=
  have safe := h.secure dn
  ⟨B.room _ _ safe.1, B.room _ _ safe.2⟩

theorem heatSale (h : Booth r w s) (B : Berth r e i air) (d : ℝ) :
    Sale (heat e i d air) w s :=
  ⟨good_heat d B.good, fun _ dn hx => (hx (B.both h dn).1).elim⟩

theorem aimSale (h : Booth r w s) (B : Berth r e i air) (d : ℝ) :
    Sale (aim e i d air) w s :=
  ⟨good_aim d B.good, fun _ dn hx => (hx (B.both h dn).1).elim⟩

end Berth

theorem chillSale : Sale (chill e i d) w s :=
  ⟨good_chill .., fun _ _ _ => Set.notMem_empty _⟩

/-! ## Warm

Assuming the two polynomial targets (heat and neutral) are eligible.
Spend a voucher matching heat, then one matching actual Z corrected
for the neutral target (with the factor 1/2). Combined with the
aiming theorem, this gives the desired optical response.
-/

namespace Warming

local notation "H" => heat e i d air
local notation "A" => aim e i d air

abbrev stove (i : Fin e.y.steps) (w : e.Wings) : Gig e :=
  desk w (addr i w .heat)

/-- Target the aiming response using actual Z. -/
def goal (i : Fin e.y.steps) (w : e.Wings) (g : Tuneup) (f : Item e.y) : Ripple :=
  -((2 : KC)⁻¹ • ((stove i w).Z f - g.line none))

variable {f b : Item e.y}

theorem wanted (h : Booth r w s) (B : Berth r e i air)
    (N : Wanted r A w s (g.line none)) (M : Earned H w s f) :
    Wanted r A w s (goal i w g f) := by
  have u := M.wantZ (B.heatSale h d).toGood rfl h (B.aimSale h d)
    (by simp only [Voucher.ask, heat, aim]; norm_num) rfl rfl
    (by
      change d - expanse e.y 156 ≤ 2 * (d / 2 - expanse e.y 151) - Gig.fee e.y
      have x : expanse e.y 151 ≤ Gig.fee e.y := by yearprice []
      have y : 3 * Gig.fee e.y ≤ expanse e.y 156 := by yearprice []
      linarith only [x, y])
  exact (u.sub h N).half.neg

private theorem payment {q : ℝ} {h a z line flux target : KC}
    (hot : h = z + flux)
    (aim : Price q (a + (z - line))) (meet : Price q (line + flux - target)) :
    Price q (h + a - target) := by
  rw [hot, show z + flux + a - target = _ from ?_]
  · exact aim.add meet
  abel

theorem pay (h : Booth r w s) (B : Berth r e i air) (G : Coupled r i d w s g)
    (M : Settled r H w s (g.line (some false)) f)
    (L : Settled r A w s (goal i w g f) b)
    {v x P} (q : ((v, x), P) ∈ r.query) :
    let z := (x, ray e v x P)
    Price (d + 2 * e.y.x)
      ((((H).gig w).item f).2 v z + (((A).gig w).item b).2 v z - g.D.goal ((eye v, x), P)) := by
  have test := M.test G (B.heatSale h d).toGood h.tray q
  let z := (x, ray e v x P)
  have cone := Cone.center h.tray q
  have hz : z ∈ zone := cone.mem_zone
  refine payment (M.itemZ rfl v z hz) ?_ (G.meets h.ok h.tray q test)
  rw [← calm_sub, L.item (show Task.aim ≠ .heat by decide) _ _ hz]
  refine rebate (L.paired v hz) ((M.pairedZ rfl v hz).sub (G.typed.paired v z)) ?_
  intro θ t
  have hp := (L.matchCone v θ t z cone).mono (temp_aim ..)
  rw [← sub_neg_eq_add (view ..)]; exact hp

theorem payKit (h : Booth r w s) (B : Berth r e i air) (G : Coupled r i d w s g)
    (hot : Wanted r H w s (g.line (some false)))
    (neutral : Wanted r A w s (g.line none)) :
    ∃ k, Warm r i d w air g.D k := by
  obtain ⟨f, M⟩ := hot.pick h (B.heatSale h d)
  obtain ⟨b, L⟩ := (wanted h B neutral M.toEarned).pick h (B.aimSale h d)
  refine ⟨fun t => if t.val = .heat then f else b, ?_, ?_, ?_⟩
  · intro t
    rcases TaskOf.brush t with rfl | rfl
    · exact ⟨(M.play.eligible.widen (finish_heat_widens ..)).budget (wage_heat ..), M.mirror⟩
    · exact ⟨(L.play.eligible.widen (finish_aim_widens ..)).budget (wage_aim ..), L.mirror⟩
  · intro v t
    rcases TaskOf.brush t with rfl | rfl
    · exact M.dark h v
    · exact L.dark h v
  · intro v x P q
    rw [Venue.wingHead, TaskOf.sum_brush]
    exact pay h B G M L q

end Warming

/-! ## Cool

Assuming eligibility of the soft-metric polynomial target.
Spend one voucher, matching transaction responses combined with
the soft term. Here we match their positive polarity to ours,
so only the soft term has a factor 1/2.
-/

abbrev deskOf (i : Fin e.y.steps) (w : e.Wings) (t : Task) :=
  desk w (addr i w t)

namespace Opponent

variable {t : Task} {f : Item e.y}

theorem stock (h : Booth r w s) (M : Opponent i d w s t f) :
    Stock w s (addr i w t) (intake e i) (opponentWage e.y e.j d t.solo) 0.17 f :=
  ⟨⟨h.ok, w.1.property, good_intake .., M.admitted⟩, M.mirror, M.housed, by norm_num, rfl⟩

theorem wanted (h : Booth r w s) (M : Opponent i d w s t f) (ht : t ≠ .heat) :
    Wanted r (chill e i d) w s ((deskOf i w t).W f false) := by
  refine (M.stock h).want h chillSale ?_ ?_ rfl ?_
  · norm_num [chill, Voucher.ask, map_ofNat]
  · exact (ite_eq_right ht).symm
  · have p : (desk w (addr i w t)).value (opponentWage e.y e.j d t.solo) =
        d - e.y.x * c 164 := by
      simp only [Gig.value, opponentWage]; split <;> abel
    rw [p]
    simp only [chill]
    yearprice []

end Opponent

namespace Cooling

/-- Target for one polarity of the cooling transaction: two opponents,
plus half a real polynomial cost. -/
def goal (i : Fin e.y.steps) (w : e.Wings) (vac iso : Item e.y) (m : Dye) : Ripple :=
  -((deskOf i w .vac).W vac false + (deskOf i w .iso).W iso false +
    (2 : KC)⁻¹ • drizzle e m)

variable {vac iso : Item e.y}

theorem wanted (h : Booth r w s)
    (V : Opponent i d w s .vac vac) (I : Opponent i d w s .iso iso)
    (soft : Wanted r (chill e i d) w s (drizzle e m)) :
    Wanted r (chill e i d) w s (goal i w vac iso m) :=
  (((V.wanted h (by decide)).add h (I.wanted h (by decide))).add h soft.half).neg

private theorem payment {q : ℝ} {a b c u v w x : Duo KC}
    (ha : Paired a u) (hb : Paired b v) (hc : Paired c w) (hx : Paired x x)
    (m : ∀ θ t, Price q (a θ t - -(b θ t + c θ t + 2⁻¹ * x θ t))) :
    Price q (calm a + calm u + (calm b + calm v) + (calm c + calm w) + calm x) := by
  have p := rebate (ha.add (hb.add hc)) hx (w := q)
    (fun θ t => by simpa only [sub_neg_eq_add, Pi.add_apply, add_assoc] using m θ t)
  simp only [calm_add] at p
  convert p using 1
  abel

theorem pay (h : Booth r w s)
    (V : Opponent i d w s .vac vac) (I : Opponent i d w s .iso iso)
    (S : Wash i d w s m) (soft : Wanted r (chill e i d) w s (drizzle e m)) :
    ∃ f, Cool r i d w vac iso m f := by
  obtain ⟨f, M⟩ := (wanted h V I soft).pick h chillSale
  have cold : Task.cool ≠ Task.heat := by decide
  refine ⟨f, (M.play.eligible.widen (finish_chill_widens ..)).budget (wage_chill ..),
    M.mirror, M.dark h, fun v x => (M.physical cold v x).mono (temp_chill ..),
    fun v x P q => ?_⟩
  have cone := Cone.center h.tray q
  let z := (x, ray e v x P)
  have hz : z ∈ zone := cone.mem_zone
  have B := V.stock h
  have C := I.stock h
  change Price _ (
    (((chill e i d).gig w).item f).2 v z +
    ((deskOf i w .vac).item vac).2 v z +
    ((deskOf i w .iso).item iso).2 v z +
    (e.linear m.mean).2 v z)
  rw [M.item cold _ _ hz, B.item (show Task.vac ≠ .heat by decide) _ _ hz,
    C.item (show Task.iso ≠ .heat by decide) _ _ hz, drizzle_quote h.ok]
  exact payment (M.paired v hz) (B.paired v hz) (C.paired v hz) (S.paired v z)
    (fun θ t => (M.matchCone v θ t z cone).mono (temp_chill ..))

end Cooling

/-! ## Polynomial targets

Thus it remains to show eligibility for polynomial targets.
The quadratic coefficient must have adequate price and support;
we also need regularity and tone conditions. In particular
width at poses **after demodulation**. See `Coupled.arc`.
-/

open Rotate Jet

abbrev tick (w : e.Wings) (p : Pos) : Clock Tone.Tick := fun _ => clk w p

abbrev color (w : e.Wings) (M : MatrixRipple) (θ : Dials) (p : Pos) :=
  M p.1 θ (tick w p) (actual (e.wing w) p)

/-- A polynomial target made from a matrix coefficient. Conditions
for making it into a Picker target. -/
structure Plaid (a : Voucher e) (w : e.Wings) (s : Spool)
    (M : MatrixRipple) : Prop where
  price (v θ t x) : Price a.heart (M v θ t x)
  touch (v θ t x) : M v θ t x ≠ 0 → Touch w s (K.real a.ask) 0.116 v x (t 0)
  dials (v t x) : PeriodicZ (fun θ => M v θ t x)
  tile (v θ x) : PeriodicZ (fun t => M v θ t x)
  rotates {v v' u n} : e.group.Jump v v' u n → ∀ θ t x,
    M v' θ t ((Iso.az u n).pos x) = (Iso.az u n).mat (M v θ t x)
  untiled : (e.gear w.1).tiled = false → ∀ v θ t t', M v θ t = M v θ t'
  lifts : Lifts (Function.uncurry (color w M))
  arc {X p} : Flight (e.y.aim e.j 135000) X →
    Probe (e.wing w) a.start.S a.start.u p → Noon w s (p 0) →
    Arc (fun t => color w M (X t - clocking e (actual (e.wing w) (p t))) (p t))
  hum (p : Pos) : Noon w s p → ∀ i j, Hum a.start (a.rate w) p.1 (actual (e.wing w) p)
    (fun θ => color w M θ p i j)

variable {a : Voucher e} {M : MatrixRipple}

theorem Plaid.snaps (h : Booth r w s) (ha : a.Good) (P : Plaid a w s M) :
    Snaps w s a.start (a.rate w) (ringlet M) := by
  intro ξ _
  have send := h.send ξ
  change Crop _ _ _ _ (fun θ p => pol (color w M θ p) ((station w p).send ξ))
  refine ⟨?_, fun _ θ n hn => congrArg (pol · _) (P.dials _ _ _ θ n hn),
    ?_, fun hX hp dn =>
      pol_arc (P.arc hX hp dn) (send.arc ha.start.range hp (day_of_noon dn)), ?_⟩
  · intro p q θ tw dn
    obtain ⟨t, z, roll⟩ := h.toLoom.act tw (day_of_noon dn)
    have eqn (v x) : M v θ (tick w q) x = M v θ (tick w p) x := by
      rcases roll.clk with i | unt
      · have k : CartInt (tick w q - tick w p) :=
          cartInt_pi.mpr fun _ => cartInt_k.mpr i
        simpa only [add_sub_cancel] using P.tile v θ x (tick w p) _ k
      rw [P.untiled unt _ _ _ (tick w p)]
    dsimp only [color]
    rw [roll.frame.send, roll.actual, eqn, P.rotates roll.jump, poly_rotate]
  · exact pol_lifts (P.lifts.mono (Set.subset_univ _))
      (send.lifts.comp (.snd .id)
        (fun _ hp => day_of_noon (Lit.mono hp (by norm_num) (by norm_num))))
  · intro p dn
    exact song_pol h.ok.badge.good.disjoint _ (P.hum _ dn)

theorem Plaid.want (h : Booth r w s) (ha : Sale a w s) (P : Plaid a w s M) :
    Wanted r a w s (ringlet M) where
  tile v θ z _ t n hn := congrArg (pol · z.2) (P.tile v θ z.1 t n hn)
  weft := (P.snaps h ha.toGood).slip h ha
  broad θ p dn := a.broad_quadratic h.ok (noon_lamp h dn)
    (M := color w M θ p) (Y := ringlet M) rfl (P.price _ _ _ _)
  shadow v θ t z _ n := by
    have e : M v θ t z.1 = 0 := not_ne_iff.mp fun nz => n (P.touch v θ t z.1 nz)
    rw [ringlet, wave, e, pol_zero]; exact .zero

theorem tick_lifts (h : Booth r w s) :
    Lifts (fun q : Dials × Pos => tick w q.2) :=
  .pi fun _ => (LiftsOn.snd .id).post h.clk_lifts

theorem actual_lifts (h : Booth r w s) (ha : a.Good) :
    Lifts (fun q : Dials × Pos => actual (e.wing w) q.2) :=
  (LiftsOn.snd .id).post (h.toLoomBase.woven_actual ha.start.range).lifts

/-- Soft price. -/
theorem Wash.plaid (h : Booth r w s) (S : Wash i d w s m) :
    Plaid (chill e i d) w s (spring e m) := by
  let a := chill e i d
  have ha : a.Good := good_chill ..
  have range := ha.start.range
  have nom := (h.ok.active w).quality.nominal_inv
  refine ⟨fun v _ t x => ?_, fun v _ t x n => ?_, fun _ _ _ _ _ _ => rfl,
    ?_, fun j => S.rotates h.ok j, ?_, ?_, ?_, fun _ _ _ _ => Tuning.Song.const _⟩
  · exact effect.price ((S.price v (t 0) x).mono (heart_chill e i d))
      (h.ok.nom.healthy v x).inv_price
  · refine (S.support v (t 0) x fun hz => n (by rw [spring, hz, effect.zero])).mono ?_ le_rfl
    norm_num [chill, Voucher.ask, map_ofNat]
  · intro v θ x t n hn
    dsimp only [spring]
    rw [S.periodic v (t' := t 0)]
    simpa using cartInt_k.mp (cartInt_pi.mp hn 0)
  · intro ht v θ t t'
    funext
    rw [spring, spring, S.untiled ht v _ (t' 0)]
  · have x := actual_lifts h ha
    have v : Lifts (fun q : Dials × Pos => q.2.1) := .fst (.snd .id)
    have V : Lifts (fun q : Dials × Pos => eye q.2.1) := .pi fun _ => v
    exact S.pull (θ := Prod.fst) ((V.pair x).post nom.lifts) v (tick_lifts h) x
  · intro X p _ hp dn
    have x := h.toLoomBase.flight_actual range hp (h.on (day_of_noon dn))
    have v : Flight a.start.S (fun t => eye (p t).1) := .pi fun _ => hp.flight_v
    refine effect.arc (((v.pair x).mono ((range.b_le w).trans range.half_le)).arc_comp nom) ?_
    obtain ⟨f, wf, eqn⟩ := S.woven
    have b : (intake e i).Widens a.start := widens_bump _ (toll_bounds _).1
    exact (wf.arc (hp.mono b.S b.u)).congr fun t ht =>
      eqn _ ((h.near_lit range (hp.near ht) dn).mono le_rfl (by norm_num))

namespace Coupled

variable (G : Coupled r i d w s g)
include G

/-- Windowed matrix arc width, demodulated at actual position. -/
theorem arc (h : Booth r w s) (ha : a.Good) (k : Part)
    (hw : width e i 0.10 ≤ a.start.S)
    {X p} (hX : Flight (e.y.aim e.j 135000) X)
    (hp : Probe (e.wing w) a.start.S a.start.u p) (dn : Noon w s (p 0)) :
    Arc (fun t => color w (g.raw k) (X t - clocking e (actual (e.wing w) (p t))) (p t)) := by
  have hw' : g.D.w ≤ _ := G.opt.w_eq.le.trans hw
  have v := hp.flight_v.mono hw'
  have x := (h.toLoomBase.flight_actual ha.start.range hp (h.on (day_of_noon dn))).mono hw'
  have f := hX.mono (show Tone.cost e.y e.j ≤ _ by yearprice [])
  have win : Arc (fun t => g.win (p t).1 (tick w (p t), actual (e.wing w) (p t))) := by
    obtain ⟨z, wz, eqn⟩ := G.opt.woven
    refine (wz.arc (hp.mono hw ha.start.u_lo)).congr (fun t ht => ?_)
    exact eqn _ _ _ (h.on (day_of_noon (h.near_lit ha.start.range (hp.near ht) dn)))
  have z := G.typed.arc k v.arc f.arc x.arc win v.mapsTo f.mapsTo x.mapsTo
  simp only [G.scene] at z
  exact z

theorem want (h : Booth r w s) (ha : Sale a w s)
    (B : Berth r e i a.start.air) (hi : a.i = i) (k : Part)
    (hp : a.heart ≤ -Tone.fee e.y e.j + (k.energy d - Tone.cost e.y e.j))
    (hw : width e i 0.10 ≤ a.start.S)
    (hk : a.rate w = Tuning.mark (tag i w) k.polarity)
    (hg : K.real a.ask ≤ 0.9) :
    Wanted r a w s (g.line k) := by
  refine Plaid.want h ha (M := g.raw k) {
    price := fun v θ t x => (G.typed.raw_price k v θ t x).mono (by rwa [G.opt.d_eq])
    touch := fun _ _ _ _ n => (touch_of_spot (G.supported n)).mono hg (by norm_num)
    dials := G.typed.raw_dials k
    tile := G.typed.raw_t k
    rotates := fun j => G.rotates h.ok j k
    untiled := fun n => G.untiled n k
    lifts := ?_
    arc := G.arc h ha.toGood k hw
    hum := ?_
  }
  · have v : Lifts (fun q : Dials × Pos => q.2.1) := .fst (.snd .id)
    exact G.typed.lifts k v (.fst .id) (tick_lifts h) (actual_lifts h ha.toGood)
  · intro p dn c j
    have mi : tag i w ∈ a.start.keys e.y := by
      change i.val < a.start.h
      rw [ha.toGood.h, hi]
      exact Nat.lt_succ_self _
    have song := G.typed.song k p.1 (tick w p) _ mi (B.both h dn).2 c j
    rwa [G.scene, ← hk] at song

theorem warm (h : Booth r w s) (B : Berth r e i air) :
    ∃ f, Warm r i d w air g.D f := by
  apply Warming.payKit h B G
  · refine G.want h (B.heatSale h d) B rfl _ (heart_heat ..) ?_ rfl ?_
    · simp only [width, heat, stage]; yearprice []
    norm_num [heat, Voucher.ask, map_ofNat]
  · refine G.want h (B.aimSale h d) B rfl _ (heart_aim ..) ?_ (Tuning.mark_zero _).symm ?_
    · simp only [width, aim, heat, stage, bump, Voucher.finish]; yearprice []
    norm_num [aim, Voucher.ask, map_ofNat]

end Coupled

theorem Wash.cool (h : Booth r w s) {vac iso}
    (V : Opponent i d w s .vac vac) (I : Opponent i d w s .iso iso)
    (S : Wash i d w s m) :
    ∃ f, Cool r i d w vac iso m f :=
  Cooling.pay h V I S ((S.plaid h).want h chillSale)

end

/-- Optical transaction solver. -/
public theorem theory [Stave.Theory] [Tuning.Theory] [Pass.Theory] : Theory where
  warm he hr hs _ hl ha opt := by
    obtain ⟨_, G, rfl⟩ := coupled he he.suit opt
    exact G.warm (booth he hr hs) ⟨hl, ha⟩
  cool he hr hs _ V I S :=
    S.cool (booth he hr hs) V I

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Visage.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage
