module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.Sidewall

/-!
# Contact accounting

The strategy (`strategy`, `Book`, `Page`, `Account`) and its payments:

* Exposures (`Account.signal`) and payments there.
* Crossings within these tracks and with earlier ones.
* Extra payments (e.g. single-day, and at top).

The drive rules were specified previously, so here the walks we
talk about are given to be following those rules. Gaining in an earlier
layer along such a walk is the tricky one. See `Account.ahead_bridge`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Buoy ZoomCalc.KLinear

open Ultra Set ZoomCalc

/-!
## How to read the day charts

We now specify our strategy. Here we ask directly for conditions on
the chart fields and each day's sleeve. (These come later using the
Keeper renderer.) We combine this with
the prepared geometry to get all single-day facts like prediction
of slopes by glyphs. From that the local quantitative replies.

-/

section Reading

open ZoomCalc.Cart

lemma rank_idx (i : Track) : (idx i).rank = if i = 0 then 6 else 7 := by
  simp [idx, Zinc.Token.rank, role]; split <;> rfl

namespace Mercury

open AxK Bay Silo Zinc
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Zoom]

/-- Aperture fields of the charts. -/
structure Book where
  D : Brochure → Track → Bool → Pin → K
  E : Brochure → Track → Bool → Pin → K

def tag (i : Track) : Panel := if i = 0 then .wide else .upper

section

variable (L : Book) (c : Coupon) (i : Track)

/-- The reply only depends on a Bool and the spatial center.
We write it also for other choices, say to test formulas on top. -/
def response (k : Bool) (x : KV 4) : Reply where
  D d := L.D (c.day d) i k
  E d := L.E (c.day d) i k
  test := {v | Steer c.y.hall i x v}
  tag := some (tag i)

/-- Mercury strategy on the track. -/
def strategy [Screen] : Plan where
  solid q := Strong c.y.hall (rail c.y) i q.x.2
  flag d := Flag (c.day d) i
  reply q := response L c i (badge c.y.hall i q.x.2) q.x.2
  onFoot w := Ride (c.day w.day) i w

end

/-! ### Single day -/

variable [PiecerAll]

abbrev cover (b : Brochure) (i : Track) :=
  Wallet.silk (role i) b i.val

def worth (b : Brochure) (i : Track) (w : Bool) (x : Pin) :=
  (cover b i x.1).val w x.2

/-- A day on the books. The worth is given by the award in every seat,
and the chart fields really pull back to D,E (locally there). We can
**find** seats if the day's valuation is nontrivial. The panel
"eye" locates us well enough to count as `Seen`. -/
structure Page (L : Book) (h : Hall K) (wire : K → K) (dw : ℝ) (μ : K) (b : Brochure) : Prop
    extends Grant h wire dw μ b where
  sea {x} : 0.021 ≤ h.R x → 2 * h.d ^ s 603 < h.level x ∧ h.off x ≤ -1
  mem (i w x) : worth b i w x ∈ Icc (-70) 30
  lifts (i w) : Lifts (worth b i w)
  liftsD (i k) : Lifts (L.D b i k)
  liftsE (i k) : Lifts (L.E b i k)
  recover {i x w} : -70 < worth b i w x → ∃ e q, Seat b i x e q
  peek {i} {x : Pin} {P} :
    0.3 ≤ ((cover b i x.1).panel P).eye x.2 → Seen h wire i x.2
  val {i x e q} : Seat b i x e q → ∀ w, worth b i w x = award b i e w x.1 q
  fields {i x e q} : Seat b i x e q → ∀ k,
    HolAt (L.D b i k) x ∧ HolAt (L.E b i k) x
  pulls {i x e q} : Seat b i x e q → ∀ k, ∀ᶠ r in nhdsZ q,
    L.D b i k (pin i b e x.1 r) = edgeD i b k x.1 r ∧
    L.E b i k (pin i b e x.1 r) = edgeE i b k x.1 r

def inequality (L : Book) (b : Brochure) (i : Track) (k : Bool) (α : K) (x : Pin) :=
  L.D b i k x - α * L.E b i k x

namespace Page

variable {L : Book} {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Page L h wire dw μ b)
include c
variable {i : Track} {x : Pin} {e : Bool} {q : KV 4}

lemma data (m : Seat b i x e q) (k) :
    L.D b i k x = edgeD i b k x.1 q ∧ L.E b i k x = edgeE i b k x.1 q := by
  simpa only [Set.mem_ofPred_eq, m.pin_eq] using mem_of_mem_nhdsZ (c.pulls m k)

lemma fare_val (f : Fare b i x e q) : -20 ≤ worth b i false x :=
  (c.val f.toSeat false).symm ▸ c.fare_award f

lemma has_fare (v : -12 ≤ worth b i false x) : ∃ e q, Fare b i x e q := by
  obtain ⟨e, q, m⟩ := c.recover (lt_of_lt_of_le (by norm_num) v)
  exact ⟨e, q, c.fare_of m ((c.val m false) ▸ v)⟩

lemma flag_good (f : Flag b i x) (k) : 42 * L.E b i k x ≤ L.D b i k x := by
  obtain ⟨_, _, m, _, d⟩ := f
  rw [(c.data m k).1, (c.data m k).2]
  exact d k

variable [AxK.Theory] [GenericTheory]

lemma paid_value {w} (v : -70 < worth b i w x) : Paid h wire i x.2 := by
  obtain ⟨_, _, m⟩ := c.recover v
  exact c.paid m ((c.val m w) ▸ v)

lemma flag_paid (f : Flag b i x) : Paid h wire i x.2 := by
  obtain ⟨_, _, k⟩ := c.flag_fare f
  exact c.fare_paid k

variable [ArcTheory] [IntegrationTheory] [ElemTheory]

/-! #### Operations from the worth -/

lemma slide_value {x' : Pin} (a : Seen h wire i x.2)
    (d : High (10 * b.slip.fee.deep) (x' - x)) (w : Bool) :
    High 0 (worth b i w x' - worth b i w x) := by
  obtain ⟨_, _, m⟩ := c.vacant (c.geo.seen_aboard a)
  obtain ⟨_, m', _, v⟩ := c.slide m a d
  rw [c.val m', c.val m]
  exact v w

lemma step_value {x y} (d : High (10 * b.slip.fee.deep) (y - x)) (w : Bool) :
    High 0 (worth b i w y - worth b i w x) := by
  by_cases h : -70 < worth b i w x
  · exact c.slide_value (c.geo.seen (c.paid_value h)) d w
  by_cases k : -70 < worth b i w y
  · exact (c.slide_value (c.geo.seen (c.paid_value k)) d.sub_symm w).sub_symm
  rw [show worth b i w y - worth b i w x = 0 by klinear [c.mem i w x, c.mem i w y, h, k]]
  exact High.zero

open Wallet in
lemma width {x y} (j : jacket b (role i) x y) (w : Bool) :
    High 0 (shut (worth b i w y) - shut (worth b i w x)) := by
  have d := c.jacket_cost (by unfold role; split <;> decide) j
  exact (c.step_value (i := i) d w).of_abs_le (by unfold shut; klinear)

lemma strong (a : Strong h wire i x.2) (w) :
    worth b i w x = 30 := by
  obtain ⟨_, _, m⟩ := c.vacant (c.geo.strong_aboard a)
  exact (c.val m w).trans (c.rich m a w)

/-! #### Slopes via chart velocities

Putting `tip_rate` to work. Unwrap the test vector (bounded:
even the radial speed is bounded in our tests). We can indeed
pull back the derivative: the fields are valid as germs in pose.
Now `tip_rate`, which involves the ruling chart inverse, and reflect
the angular term to our hemisphere convention.
-/

section

variable (m : Seat b i x e q) (k : Bool)
include m
variable {α : K}

omit [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma hol_inequality (α : K) : HolAt (inequality L b i k α) x :=
  (c.fields m k).1.sub ((HolAt.const α).mul (c.fields m k).2)

omit [IntegrationTheory] [ElemTheory] in
private lemma pull (v r : KV 4) (hr : difZ (run i b e x.1) q r = (c.frame m).spool.vel v) :
    HasDifZ (amount b i k α x.1) q r (difZ (inequality L b i k α) x (0, v)) := by
  have y : HasDifZ (pin i b e x.1) q r (0, v) := by
    have t := (((c.shape i e x.1).hol m.slab).hasDifZ r).comp (c.cart_holAt _)
    rw [(cart_dif _ _ _).difZ, hr] at t
    have j : tangent b.hall.s (run i b e x.1 q) ((c.frame m).spool.vel v) = v := by
      rw [c.hall]
      exact (c.frame m).spool.tangent_vel v
    rw [j] at t
    exact (HasDifZ.const _).pair t
  have t := y.comp (g := inequality L b i k α) (by rw [m.pin_eq]; exact c.hol_inequality m k α)
  rw [m.pin_eq] at t
  apply t.congr
  exact (c.pulls m k).mono fun z p => by
    dsimp only [inequality, amount]
    rw [p.1, p.2]

lemma echo (ha : α ∈ heights) :
    Echo h i x.2 k (fun v => difZ (inequality L b i k α) x (0, v)) := by
  let u := (c.hol_inequality m k α).difZLinear
  constructor
  · intro a v
    simpa using! map_smul u a (0, v)
  · intro v w
    simpa using! map_sub u (0, v) (0, w)
  intro v trim
  have f := c.frame m
  have s := f.spool
  have vel : size (s.vel v) ≤ 2e6 := by
    apply by_entries
    intro l
    by_cases e : l = 2
    · rw [e, s.radial_vel]
      exact trim.radial.trans (by norm_num)
    exact (s.vel_bound v l e).trans (by klinear [trim.size])
  have r := c.tip_rate ha (Plate.slab_mono (by norm_num) (c.inside m))
    (s.vel v) (c.pull m k v) vel
  dsimp only at r
  rw [s.radial_vel, s.latitude_vel, f.reflects] at r
  have w : |Wing.sign e * run i b e x.1 q 3| < 0.97 := by
    rw [abs_mul, abs_wing, one_mul]
    exact f.band.trans (by norm_num)
  refine ⟨_, (board.ready i).stretchK w, ?_⟩
  have switch (a x y : K) : |x * a - tip k y| = |tip k x * a - y| := by
    cases k
    · simp [tip]
      klinear
    · rfl
  rw [switch]
  exact r

lemma echoD : Echo h i x.2 k (fun v => difZ (L.D b i k) x (0, v)) := by
  have z : inequality L b i k 0 = L.D b i k := by ext; simp [inequality]
  rw [← z]
  exact c.echo m k (by constructor <;> norm_num)

end
end Page

/-! ### Coupon accounts

In this part we read off our strategy as installed for a given
coupon. This is enough to give strategic replies everywhere.
-/

variable [Screen] [Iron] [Peaks]

structure Account (L : Book) (c : Coupon) (μ : K) : Prop
    extends Crowned c.y.hall (rail c.y) where
  page (d) : Page L c.y.hall (rail c.y) c.dw μ (c.day d)
  flip : c.pair → FreshPair c.y c.z c.dw μ
  solo : c.pair = false → c.z = c.y
  valid (i) : (idx i).Valid
  tracks {X : Token} : X.role = .bridge ∨ X.role = .mate → X.Valid → ∃ i, idx i = X
  plan (i) : Iron.get c (idx i) = strategy L c i
  arch : Anchorage c
  funds : Funded c .arc

namespace Account
variable {L : Book} {c : Coupon} {μ : K} (t : Account L c μ)
include t

variable {i : Track} {q : Query}

lemma yr : Page L c.y.hall (rail c.y) c.dw μ c.y := t.page false

lemma void (a : Anchor c q) (k : (idx i).rank ≤ q.rank) :
    ¬ Strong c.y.hall (rail c.y) i q.x.2 := by
  have v := a.void (t.valid i) k
  rw [t.plan] at v
  exact v

lemma flag (d x) :
    (Iron.get c (idx i)).flag d x ↔ Flag (c.day d) i x := by
  rw [t.plan]; rfl

lemma onFoot (w : Walk) :
    (Iron.get c (idx i)).onFoot w ↔ Ride (c.day w.day) i w := by
  rw [t.plan]; rfl

lemma ride {w} (a : Step c (idx i) w) : Ride (c.day w.day) i w :=
  (t.onFoot w).mp a.onFoot

lemma reply_eq :
    reply c (idx i) q = response L c i (badge c.y.hall i q.x.2) q.x.2 := by
  rw [reply, t.plan]; rfl

lemma test {v} : v ∈ (reply c (idx i) q).test ↔ Steer c.y.hall i q.x.2 v := by
  rw [t.reply_eq]; rfl

lemma tag : (reply c (idx i) q).tag = some (tag i) := by rw [t.reply_eq]; rfl

section
variable {d : Bool} {x : Pin} {e : Bool} {z : KV 4} (m : Seat (c.day d) i x e z)
include m

lemma value_eq (w) : value c (idx i) d w x = award (c.day d) i e w x.1 z :=
  (t.page d).val m w

lemma D : (reply c (idx i) q).D d x = edgeD i (c.day d) (badge c.y.hall i q.x.2) x.1 z := by
  rw [t.reply_eq]
  exact ((t.page d).data m _).1

lemma E : (reply c (idx i) q).E d x = edgeE i (c.day d) (badge c.y.hall i q.x.2) x.1 z := by
  rw [t.reply_eq]
  exact ((t.page d).data m _).2

lemma cost (w) :
    (reply c (idx i) q).cost c.y.hall d w x =
      pay (c.day d) i w (badge c.y.hall i q.x.2) x.1 z := by
  rw [Reply.cost, t.tag, pay, (t.page d).hall, ← t.E (q := q) m]
  by_cases k : i = 0 <;> cases w <;> simp [Mercury.tag, k]

end

/-! #### Soundings

The `Sound` condition on a due slot. It was enough to have
a seen point in the nudge, and a few exclusions: of relevant
cores, and (in the corridor) of too small an arch gap.

Once this is established we can read the worth throughout
the scope (enlarged nudge). There are seats throughout, and
the badge there is the same as at the center.
-/

lemma front_here {x} (a : Aboard c.y.hall (rail c.y) i x) (w : gap c.y x ≤ 1e-5) :
    Front c.y x :=
  ⟨t.front a w, a.clearance.trans (gate_test ..).1, (t.room a).2.1⟩

lemma steers_clear (u : Anchor c q) (k : 5 ≤ q.rank) (a : Aboard c.y.hall (rail c.y) i q.x.2) :
    1e4 * stripe c.y.hall ≤ gap c.y q.x.2 := by
  by_contra! w
  exact t.arch.keep u k (t.front_here a (w.le.trans (by unfold stripe; buoy t.tiny))) w.le

variable [AxK.Theory] [GenericTheory]

lemma seen_scan (s : Scan c (idx i) (Iron.get c (idx i)).flag q) :
    ∃ x ∈ Zinc.nudge c.y.hall q, Seen c.y.hall (rail c.y) i x.2 := by
  obtain ⟨x, n, d, h⟩ := s
  refine ⟨x, n, ?_⟩
  rcases h with ⟨_, _, v⟩ | ⟨_, _, v⟩ | v
  · exact t.seen ((t.page d).paid_value (lt_of_lt_of_le (by norm_num) v))
  · exact (t.page d).peek v
  · exact t.seen ((t.page d).flag_paid ((t.flag ..).mp v))

variable [ArcTheory] [IntegrationTheory]

section

variable (a : Due c q (idx i))
include a

lemma signal : Sound c.y.hall (rail c.y) i q := by
  obtain ⟨x, n, v⟩ := t.seen_scan a.scan
  have k : 6 ≤ q.rank := le_trans (by rw [rank_idx]; split <;> omega) a.rank
  exact t.sound (fun h => (a.anchor.high h).imp id And.right) n v
    (t.void a.anchor (by simpa [rank_idx])) (t.void a.anchor a.rank)
    (t.steers_clear a.anchor (by omega))

lemma center_clear : Clear c.y.hall (rail c.y) i q.x.2 :=
  t.center (t.signal a)

lemma center_aboard : Aboard c.y.hall (rail c.y) i q.x.2 :=
  t.aboard (t.center_clear a)

lemma clear_at {x} (s : Scope c.y.hall q x) :
    Clear c.y.hall (rail c.y) i x.2 :=
  t.clear_scope (t.signal a) s

lemma aboard_at {x} (s : Scope c.y.hall q x) :
    Aboard c.y.hall (rail c.y) i x.2 :=
  t.aboard (t.clear_at a s)

variable [ElemTheory] {x} (s : Scope c.y.hall q x)
include s

lemma seat (d) : ∃ e z, Seat (c.day d) i x e z :=
  (t.page d).vacant (t.aboard_at a s)

lemma formula (d w) :
    value c (idx i) d w x =
      rate ((reply c (idx i) q).D d x / (reply c (idx i) q).cost c.y.hall d w x) := by
  obtain ⟨_, _, m⟩ := t.seat a s d
  rw [t.value_eq m, t.D m, t.cost m, ← t.badge_scope (t.signal a) s]
  exact (t.page d).face_only m (t.clear_at a s) w

lemma width_at (d) :
    (reply c (idx i) q).E d x ∈ Ioc 0 (gamma c.y.hall / 1000) := by
  obtain ⟨_, _, m⟩ := t.seat a s d
  rw [t.E m]
  exact ⟨(t.page d).edge_pos ..,
    le_trans ((t.page d).edge_discount ..) (by rw [(t.page d).hall])⟩

lemma hol_at (d) :
    HolAt ((reply c (idx i) q).D d) x ∧ HolAt ((reply c (idx i) q).E d) x := by
  obtain ⟨_, _, m⟩ := t.seat a s d
  rw [t.reply_eq]
  exact (t.page d).fields m _

lemma echo (d) {α} (ha : α ∈ heights) :
    Echo c.y.hall i x.2 (badge c.y.hall i q.x.2) ((reply c (idx i) q).slope d α x) := by
  obtain ⟨_, _, m⟩ := t.seat a s d
  rw [t.reply_eq]
  exact (t.page d).echo m _ ha

lemma echoD (d) :
    Echo c.y.hall i x.2 (badge c.y.hall i q.x.2)
      (fun v => difZ ((reply c (idx i) q).D d) x (0, v)) := by
  obtain ⟨_, _, m⟩ := t.seat a s d
  rw [t.reply_eq]
  exact (t.page d).echoD m _

end

/-! #### Comparing years

Use compatible poses: once we have a seat for one of the days,
get one for the other with the same frame. Then the comparisons
at the poses (`change_portion`, `drift`).
-/

variable [ElemTheory] {x : Pin}

lemma same_portion (b : Clear c.y.hall (rail c.y) i x.2)
    {d e z} (m : Seat (c.day d) i x e z) :
    High 0 (value c (idx i) false false x - portion c.y i false x.1 z) := by
  have exact_y {z} (m : Seat c.y i x e z) :
      value c (idx i) false false x = portion c.y i false x.1 z :=
    (t.yr.val m false).trans (t.yr.portion_only m b false)
  cases d
  · rw [exact_y m, sub_self]; exact High.zero
  change Seat c.z i x e z at m
  cases hy : c.pair
  · rw [t.solo hy] at m
    rw [exact_y m, sub_self]; exact High.zero
  obtain ⟨_, n, k⟩ := t.yr.vacant_at (t.aboard b) ((t.page true).frame m)
  rw [exact_y n]
  exact (t.flip hy).change_portion n.slab m.slab k.symm

section
variable (a : Due c q (idx i))
include a

lemma drift (s : Scope c.y.hall q x) (hy : c.pair) :
    let r := reply c (idx i) q
    High 0 (r.E true x / r.E false x) ∧ High 0 ((r.D true x - r.D false x) / r.E false x) := by
  have o := t.aboard_at a s
  obtain ⟨_, _, n⟩ := (t.page false).vacant o
  obtain ⟨_, m, k⟩ := (t.page true).vacant_at o ((t.page false).frame n)
  dsimp only
  rw [t.D m, t.E m, t.D n, t.E n]
  exact ⟨(t.flip hy).shrink .., (t.flip hy).drift n.slab m.slab k _⟩

/-! #### Local invoice -/

lemma current : Current c (idx i) q (reply c (idx i) q) where
  pos d _ n := (t.width_at a (t.nudge_scope n) d).1
  value d w _ _ n := (t.nudge_germ n).mono fun _ s => t.formula a s d w
  depth_lift d := by rw [t.reply_eq]; exact ((t.page d).liftsD i _).mono (subset_univ _)
  retreat_lift d := by rw [t.reply_eq]; exact ((t.page d).liftsE i _).mono (subset_univ _)
  depth d _ n := (t.hol_at a (t.nudge_scope n) d).1
  retreat d _ n := (t.hol_at a (t.nudge_scope n) d).2
  shrink h n := (t.drift a (t.nudge_scope n) h).1
  drift h n := (t.drift a (t.nudge_scope n) h).2
  solo h := by rw [t.reply_eq]; simp [response, Coupon.day, t.solo h]

lemma corner_gain {v} (m : Inward c.y.hall i q.x.2 (badge c.y.hall i q.x.2) v) (d)
    {α x} (ha : α ∈ heights) (n : x ∈ box c.y.hall q) :
    bite c.y.hall ≤ (reply c (idx i) q).slope d α x v :=
  (show bite c.y.hall ≤ p ^ 13 by unfold bite; buoy t.tiny).trans
    (t.box_slope (t.center_aboard a) n.2 m (t.echo a (t.box_scope n) d ha))

lemma gain {v} (m : Inward c.y.hall i q.x.2 (badge c.y.hall i q.x.2) v) (d)
    {α} (ha : α ∈ heights) :
    let z := (reply c (idx i) q).slope d α q.x v
    0 < z ∧ Low 0 z := by
  have r := t.center_slope (t.center_aboard a) m (t.echo a (t.here q) d ha)
  exact ⟨(pow_pos p_pos _).trans_le r, (p_low 13).of_abs_le (by buoy t.tiny [r])⟩

lemma corner : CurrentCorner c.y.hall q (reply c (idx i) q) where
  lip d _ _ _ ha n :=
    t.speed_limit (t.aboard_at a (t.box_scope n)) (t.echo a (t.box_scope n) d ha)
  trial := by
    obtain ⟨v, j, s, m⟩ := t.trial (t.center_aboard a) (badge c.y.hall i q.x.2)
    exact ⟨v, t.test.mpr j, s, fun d _ ha _ n => t.corner_gain a m d ha n⟩

lemma radial (h : q.high) {x} (n : x ∈ Zinc.nudge c.y.hall q) (d) :
    let z := difZ ((reply c (idx i) q).D d) x (0, c.y.hall.s • Room.Zones.ray x.2)
    z < 0 ∧ ExactPrice 0 z := by
  have e := t.echoD a (t.nudge_scope n) d
  rw [((t.signal a).high h).2.2.1] at e
  exact t.falling (t.aboard_at a (t.nudge_scope n)) e

lemma fees_high (h : q.high) : CurrentHigh c.y.hall (idx i) q (reply c (idx i) q) := by
  obtain ⟨top, _, tag, _⟩ := (t.signal a).high h
  exact {
    top := fun _ => by
      rw [t.tag]
      simp only [Mercury.tag, idx, role]
      split <;> exact ⟨rfl, rfl⟩
    polar_only := fun p => by klinear [p.2, (t.compass (t.center_aboard a)).u_far]
    lower := fun g => (g top).elim
    width := fun d _ n => (t.width_at a (t.nudge_scope n) d).2
    falling := by
      intro d α _ ha
      have e := t.echo a (t.here q) d ha
      rw [tag] at e
      obtain ⟨r, p⟩ := t.falling (t.center_aboard a) e
      exact ⟨r, p.low⟩
    rising := fun _ _ _ g => (g top).elim
    polar_pole := by simp [idx, role]; split <;> simp
  }

end

section

variable {w : Walk} (s : Step c (idx i) w)
include s

omit [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma on_due {u} (o : On c (idx i) w q u) : Due c q (idx i) := by
  obtain ⟨_, _, _, d⟩ := t.ride s
  have v := (t.page w.day).fare_val (d.pass o.time).toFare
  refine ⟨s.valid, o.rank, o.anchor, q.x, .inl rfl, w.day, .inl ⟨false, by simp, ?_⟩⟩
  rw [o.pos]
  exact le_trans (by norm_num) v

omit [ElemTheory] in
lemma leads {u} (m : u ∈ w.span)
    (k : Clear c.y.hall (rail c.y) i (w.trace u).2) :
    Steer c.y.hall i (w.trace u).2 (w.velocity u) := by
  obtain ⟨_, _, _, d⟩ := t.ride s
  have f := t.page w.day
  exact f.steers (d.pass m) d.sign (f.velocity d m) k

omit [ElemTheory] [ArcTheory] [IntegrationTheory] in
lemma aboard_walking {u} (m : u ∈ w.span) :
    Aboard c.y.hall (rail c.y) i (w.run u) := by
  obtain ⟨_, _, _, d⟩ := t.ride s
  exact (t.page w.day).fare_aboard (d.pass m).toFare

/-- Walk obligations. Notably the old-value stability: at exposures
the older day's worth on a walk is always close to that day's
`portion` at the driving label. -/
lemma walks : Walks c (idx i) w := by
  obtain ⟨e, z, δ, d⟩ := t.ride s
  have f := t.page w.day
  constructor
  · exact f.regular d
  · exact f.hol d
  · exact fun g m => (t.flag ..).mpr ((d.pass m).flag g)
  · exact fun o => (t.on_due s o).scan
  · intro q u o
    refine ⟨1, zero_lt_one, fun _ => rfl, t.test.mpr ?_⟩
    have a := t.center_clear (t.on_due s o)
    rw [o.pos] at a
    rw [o.pos, one_smul]
    exact t.leads s o.time a
  · refine ⟨portion c.y i false w.v z, ?_⟩
    intro q u o
    have a := t.center_clear (t.on_due s o)
    rw [o.pos] at a ⊢
    rw [← portion_along c.y i false w.v (carriage_label z δ u)]
    exact t.same_portion a (d.pass o.time).toSeat

end

lemma earns (i) : Earns c (idx i) where
  value_lifts d w := (t.page d).lifts i w
  value_mem d w := (t.page d).mem i w
  solid {q} _ _ k := by
    rw [t.plan] at k
    exact le_trans (by norm_num) ((t.page q.base).strong k q.wide).ge
  current := t.current
  corner a _ := t.corner a
  high := t.fees_high
  flag {q d _} _ _ k := by
    rw [t.reply_eq]
    exact (t.page d).flag_good ((t.flag ..).mp k) _
  walk := t.walks

/-! #### Crossings among the tracks -/

section

variable {j : Track} (k : i ≠ j) (a : Due c q (idx i)) (b : Due c q (idx j))
include k a b

omit [ElemTheory] in
lemma crossing_at {x v} (s : Scope c.y.hall q x) (u : Steer c.y.hall i x.2 v) :
    Inward c.y.hall j x.2 (badge c.y.hall j q.x.2) v := by
  have l : 7 ≤ q.rank := by
    by_cases e : i = 0
    · subst i; simpa [rank_idx, k.symm] using b.rank
    · simpa [rank_idx, e] using a.rank
  exact t.crossing (t.signal a) (t.signal b) k
    (fun _ => t.void a.anchor (by rw [rank_idx]; split <;> omega)) s u

lemma cross :
    Cross c.y.hall q (idx i) (idx j) (reply c (idx i) q) (reply c (idx j) q) where
  strict d _ _ _ m h :=
    (t.gain b (t.crossing_at k a b (t.here q) (t.test.mp m)) d h).1
  high d _ _ _ _ m h :=
    (t.gain b (t.crossing_at k a b (t.here q) (t.test.mp m)) d h).2
  corner d _ _ _ _ m h :=
    t.corner_gain b (t.crossing_at k a b (t.here q) (t.test.mp m)) d h
  distinct hi := by
    rw [t.tag, t.tag]
    rcases ((t.signal a).high hi).2.2.2.1 with rfl | ⟨rfl, _⟩ <;>
      rcases ((t.signal b).high hi).2.2.2.1 with rfl | ⟨rfl, _⟩ <;>
      first | contradiction | (rintro ⟨⟩; decide)

lemma glance {w} (s : Step c (idx i) w) {u} (m : u ∈ w.span)
    (n : w.trace u ∈ Zinc.nudge c.y.hall q) (d) :
    let z := difZ ((reply c (idx j) q).D d) (w.trace u) (0, w.velocity u)
    0 < z ∧ Low 0 z := by
  have scope := t.nudge_scope n
  have l := t.leads s m (t.clear_at a scope)
  have r := t.center_slope (t.aboard_at b scope)
    (t.crossing_at k a b scope l) (t.echoD b scope d)
  exact ⟨(pow_pos p_pos _).trans_le r, (p_low 13).of_abs_le (by buoy t.tiny [r])⟩

end
end Account
end Mercury

end Reading

/-!
## Earlier layers in the wake

This is about contacts with earlier exposures. The most delicate
obligation is `Ahead`: testing the earlier valuation while moving on a
later layer's pencil. At a full query a common test direction also
enters the later exposure; but here we don't necessarily have such a
query nor is the movement obliged to be in that direction. We have
special crossing rules set up to help:

* When crossing the arch in any of our tracks, if going the wrong way,
  there's no exposure, by the calmness condition.
* When crossing the bridge in a mate, if going the wrong way, there's
  a slot ready to help, by the dust condition. From then on we can
  rely on right-way crossing with this helpful slot.
  Thus the rescue clause.

This section also collects the regular pair information and pair strategy
checks; between our tracks, with the arch, and with disjoint regions.
-/

section Crossings

open ZoomCalc.Cart

namespace Mercury

open AxK Bay Silo Zinc
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [Grain] [PiecerAll] [Zoom]

/-! ### Comparing in a pair

Here we use the zoom stability also of another layer's slot.

* If there's already some coverage (−18) at an exposure, we
  can count on at least −20 the next day.
* Conversely if there's a dust warning (−26) on either day, on
  day one we might be somewhat worse off than this, but can
  still count on −56.

In particular, a calmness signal excludes exposure of dust at
−18, and a warning lets us use dust as a rescuer. Where these
signals matter the arch can indeed be charged to its dust slot.
-/

section

omit [Request] [Design] [Forecast] [Block] [Grain] [PiecerAll]

private lemma rate_le_iff {d e a : K} (he : 0 < e) (l : -70 < a) (u : a ≤ 30) :
    a ≤ rate (d / e) ↔ (a + 50) * e ≤ d := by
  rw [← le_div_iff₀ he, rate]
  klinear [l, u]

private lemma cheap {d e : K} (he : 0 < e) (h : High 0 (d / e)) : |d| ≤ 0.01 * e := by
  have l := h.abs_lt (ExactPrice.real (c := 0.01) (by norm_num)).low
  rw [abs_div, abs_of_pos he, div_lt_iff₀ he] at l
  rw [show |K.real 0.01| = 0.01 by klinear] at l
  exact l.le

private lemma compare_rates {d e d' e' : K}
    (p : 0 < e) (n : 0 < e')
    (w : High 0 (e' / e)) (a : High 0 ((d' - d) / e)) :
    (-18 ≤ rate (d / e) → -20 ≤ rate (d' / e')) ∧
      (-26 ≤ rate (d' / e') → -56 ≤ rate (d / e)) := by
  have x := cheap p w
  have y := cheap p a
  rw [rate_le_iff p, rate_le_iff p, rate_le_iff n, rate_le_iff n]
  · klinear [p, n, x, y]
  all_goals norm_num

end

variable [Peaks]

lemma compare {c : Coupon} {X q r} (h : Current c X q r) (d : Bool) :
    (-18 ≤ value c X false false q.x → -20 ≤ value c X d false q.x) ∧
      (-26 ≤ value c X d false q.x → -56 ≤ value c X false false q.x) := by
  have m : q.x ∈ Zinc.nudge c.y.hall q := .inl rfl
  have f (k) : value c X k false q.x = rate (r.D k q.x / r.E k q.x) :=
    by have v := mem_of_mem_nhdsZ (h.value k false (by simp) m); simpa [Reply.cost, rate] using v
  cases d
  · klinear
  rw [f true, f false]
  cases k : c.pair
  · rw [(h.solo k).1, (h.solo k).2]; klinear
  · exact compare_rates (h.pos _ m) (h.pos _ m) (h.shrink k m) (h.drift k m)

variable [Iron]

lemma price_due {c : Coupon} {X : Token} {q d} (a : Anchor c q)
    (v : X.Valid) (r : X.rank ≤ q.rank) (m : -57 ≤ value c X d false q.x) :
    Due c q X :=
  ⟨v, r, a, q.x, .inl rfl, d, .inl ⟨false, by simp, le_trans (by norm_num) m⟩⟩

variable [Tube] [Screen]
namespace Account
variable {L : Book} {c : Coupon} {μ : K} (t : Account L c μ)
include t

variable {i : Track}

section

variable {q : Query} {X : Token} (b : Due c q X) (arc : X.role = .arc)
include b arc

lemma current_arc : Current c X q (reply c X q) :=
  (t.funds.slot arc b.valid).current b

lemma chord (o : Aboard c.y.hall (rail c.y) i q.x.2) :
    gap c.y q.x.2 ≤ 1e-5 ∧ Chord c q X := by
  obtain ⟨l, r⟩ := t.arch.due b arc
  have k : gap c.y q.x.2 ≤ 1e-5 := le_of_not_ge fun m =>
    l ⟨(t.room o).2.1, (t.room o).1.le, m⟩
  exact ⟨k, r (t.front_here o k)⟩

lemma no_calm {d} (o : Aboard c.y.hall (rail c.y) i q.x.2)
    (v : -18 ≤ value c X false false q.x)
    (h : 0.918 ≤ y q.x.2)
    (calm : dustLevel (c.day d) q.x ≤ 25) : False := by
  have w := (compare (t.current_arc b arc) d).1 v
  rw [((t.chord b arc o).2.edge h).1, t.arch.dust] at w
  unfold dustLevel at calm
  klinear [w, calm]

end

variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

/-! ### The arch -/

section

variable {q : Query} {X : Token} (a : Due c q (idx i)) (b : Due c q X) (arc : X.role = .arc)
include a b arc

lemma cross_arch :
    Cross c.y.hall q (idx i) X (reply c (idx i) q) (reply c X q) := by
  have o := t.center_aboard a
  obtain ⟨g, h⟩ := t.chord b arc o
  have n : ¬ q.high := by simp [h.low]
  constructor
  · intro d α v _ m ha
    have r := t.box_steer_rush o g (t.test.mp m) (w := q.x.2)
      (by rw [sub_self, size_zero]; buoy t.tiny)
    exact (pow_pos t.tiny.d_pos _).trans_le (h.rush _ r _ _ ha)
  · exact fun _ _ _ hi => (n hi).elim
  · intro d α x v k m ha u
    exact h.corner k _ u _ (t.box_steer_rush o g (t.test.mp m) u.2) _ _ ha
  · exact fun hi => (n hi).elim

lemma arch_cross :
    Cross c.y.hall q X (idx i) (reply c X q) (reply c (idx i) q) := by
  obtain ⟨g, h⟩ := t.chord b arc (t.center_aboard a)
  have k := t.center_clear a
  have f := h.beat (t.extreme k g)
  have n : ¬ q.high := by simp [h.low]
  constructor
  · intro d α v _ m ha
    exact (pow_pos t.tiny.d_pos _).trans_le (t.beat_slope k g (f _ m)
      (by rw [sub_self, size_zero]; buoy t.tiny) (t.echo a (t.here q) d ha))
  · exact fun _ _ _ hi => (n hi).elim
  · intro d α x v _ m ha u
    exact t.beat_slope k g (f _ m) u.2 (t.echo a (t.box_scope u) d ha)
  · exact fun hi => (n hi).elim

end

lemma ahead_arch {X : Token} (arc : X.role = .arc) : Ahead c (idx i) X := by
  intro _ w s g j _ u m b v
  left
  intro α ha
  have o := t.aboard_walking s m
  obtain ⟨k, h⟩ := t.chord b arc o
  obtain ⟨_, _, _, d⟩ := t.ride s
  have f := t.page w.day
  rcases f.crossing_arch (d.pass m) d.sign (f.velocity d m) g k with r | e
  · exact div_pos ((pow_pos t.tiny.d_pos _).trans_le (h.rush _ r _ _ ha))
      ((t.current_arc b arc).pos _ (.inl rfl))
  · exact (t.no_calm b arc o v.1 e.2.1 e.2.2).elim

/-! ### Rescue

Suppose we're going the wrong way on a mate crossing the
bridge. We have a warning: we're already near or within
acquisition by a dust slot of the arch. We exploit this by comparing the
rates of acquisition of this third slot (the rescuer) with the
possibly adverse movement with respect to the bridge.
-/

section

omit [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma warning {q d} (a : Anchor c q) (j : 6 ≤ q.rank)
    (w : 24 ≤ dustLevel (c.day d) q.x) :
    ∃ Z : Token, Z.Valid ∧ Z.rank ≤ q.rank ∧ Z.role = .arc ∧
      -56 ≤ value c Z false false q.x := by
  let Z := dustToken (south q.x.2)
  have v : Z.Valid := t.arch.valid _
  have k : Z.rank ≤ q.rank := le_trans (show (5 : ℤ) ≤ 6 by decide) j
  have m : -26 ≤ value c Z d false q.x := by
    rw [t.arch.dust]
    klinear (expand := [dustLevel]) [w]
  have b := price_due a v k (le_trans (by norm_num) m)
  exact ⟨Z, v, k, rfl, (compare (t.current_arc b rfl) d).2 m⟩

variable {w : Walk} {j : ℤ} {u : K}

lemma slow (s : Step c (idx i) w) (m : u ∈ w.span)
    (b : Due c (qlow j (w.trace u)) (idx 0)) {α} (ha : α ∈ heights) :
    -mild c.y ≤ alongRate c w j u (idx 0) α := by
  obtain ⟨_, _, _, d⟩ := t.ride s
  have f := t.page w.day
  have h := t.helm_trim (t.aboard_walking s m)
    (f.helm (d.pass m) d.sign (f.velocity d m))
  have o := t.center_aboard b
  have r := t.slope_le o (t.echo b (t.here _) false ha) (h.mono (by norm_num))
  obtain ⟨_, _, l⟩ := (t.page false).vacant (x := w.trace u) o
  unfold alongRate
  dsimp only
  rw [t.E l]
  exact t.yr.mild_le _ _ _ (abs_le.mp r).1

variable {e z δ} (d : Drive (c.day w.day) i w e z δ)
  (sig : δ = 1) (g : w.swing)
include d sig g

lemma fast (m : u ∈ w.span) (l : 0.918 ≤ y (w.run u))
    {Z : Token} (arc : Z.role = .arc)
    (b : Due c (qlow j (w.trace u)) Z) {α} (ha : α ∈ heights) :
    brisk c.y ≤ alongRate c w j u Z α := by
  have f := t.page w.day
  obtain ⟨k, h⟩ := t.chord b arc (f.fare_aboard (d.pass m).toFare)
  rcases f.crossing_arch (d.pass m) d.sign (f.velocity d m) g k with r | v
  · have e := (h.edge l).2
    exact div_le_div₀ (le_trans (pow_nonneg t.tiny.d_pos.le _) (h.rush _ r false _ ha))
      (h.rush _ r false _ ha) ((t.current_arc b arc).pos _ (.inl rfl)) e.le
  · klinear [sig, v.1]

lemma rescue (s : Step c (idx i) w) (m : u ∈ w.span) (h : i ≠ 0)
    (b : Due c (qlow j (w.trace u)) (idx 0))
    (l : 0.918 ≤ y (w.run u)) (k : 24 ≤ dustLevel (c.day w.day) (w.trace u)) :
    Rescue c w j u (idx 0) := by
  obtain ⟨Z, v, r, arc, a⟩ := t.warning b.anchor b.rank k
  refine ⟨Z, _, _, v, r, a, t.yr.brisk_pos, t.yr.mild_pos.le, t.yr.ratio, ?_⟩
  intro u' p a'
  have m' : u' ∈ w.span := ⟨m.1.trans p.1, p.2⟩
  constructor
  · intro z α ha
    exact t.fast d sig g m' (l.trans ((t.page w.day).progress d h sig m m' p.1))
      arc (price_due a' v r z.1) ha
  · intro z α ha
    exact t.slow s m' (price_due a' b.valid b.rank (le_trans (by norm_num) z.1)) ha

end

lemma ahead_bridge (h : i ≠ 0) : Ahead c (idx i) (idx 0) := by
  intro _ w s g j _ u m b _
  obtain ⟨_, _, _, d⟩ := t.ride s
  have f := t.page w.day
  rcases f.crossing_bridge (d.pass m) d.sign (f.velocity d m) g h (t.center_clear b)
    with k | ⟨sig, l, k⟩
  · exact .inl fun _ ha => div_pos (t.gain b k false ha).1 (t.width_at b (t.here _) false).1
  · exact .inr (t.rescue d sig g s m h b l k)

end Account

/-! ### Region checks -/

namespace Page

omit [Iron] [Peaks] [Screen]
variable {L : Book} {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Page L h wire dw μ b)
variable {i : Track} {x : KV 4} (o : Aboard h wire i x)
include c o

lemma away : ¬ Role.fly.region h x ∧ ¬ Role.rim.region h x := by
  have r := (c.geo.room o).2.1
  constructor
  · exact not_le_of_gt (lt_of_le_of_lt (by buoy c.geo.tiny) (c.sea r.1).1)
  · change ¬ h.R x ≤ _
    klinear [r]

lemma outside : h.off x ≤ -1 := (c.sea (c.geo.room o).2.1.1).2

lemma region [AxK.Theory] : (role i).region h x := by
  have k := (c.geo.compass o).off_axis
  unfold role
  split <;> exact ⟨(c.away o).1, by klinear [c.geo.room o], by klinear [k]⟩

end Page

namespace Account
variable {L : Book} {c : Coupon} {μ : K} (t : Account L c μ)
include t

variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]
variable {i : Track}

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory]
variable {x : Pin}

lemma paid {d w} (k : -60 ≤ value c (idx i) d w x ∨ (Iron.get c (idx i)).flag d x) :
    Paid c.y.hall (rail c.y) i x.2 :=
  k.elim (fun v => (t.page d).paid_value (lt_of_lt_of_le (by norm_num) v))
    (fun f => (t.page d).flag_paid ((t.flag ..).mp f))

lemma located (i) : Located c (idx i) := by
  intro d w x k
  have a := t.paid k
  have o := t.paid_aboard a
  obtain ⟨_, r, b⟩ := t.room o
  exact ⟨by klinear [r], by klinear [t.yr.outside o], fun _ => t.paid_top a, fun v => by
    have : i ≠ 0 := by rintro rfl; exact v rfl
    klinear [b this]⟩

end

omit [ElemTheory] in
lemma position {r} (k : r = .bridge ∨ r = .mate) : Local c r where
  due := by
    rintro X q rfl a
    obtain ⟨i, rfl⟩ := t.tracks k a.valid
    exact t.yr.region (t.center_aboard a)
  score := by
    rintro X d x rfl valid v
    obtain ⟨i, rfl⟩ := t.tracks k valid
    exact t.yr.region (t.paid_aboard (t.paid (.inl (le_trans (by norm_num) v))))

lemma roof {x : Pin} (o : owner c.y.hall x.2 = .bridge) (r : roof c.y.hall x.2) :
    OnRoof c x := by
  intro d w
  obtain ⟨i, f, n⟩ := t.cover o r (Compass.band_cut (by klinear [t.owns o]))
  have g := t.page d
  obtain ⟨_, _, m⟩ := g.vacant (x := x) (i := i) ⟨by buoy t.tiny [n], by klinear [f]⟩
  refine ⟨idx i, t.valid i, ?_, fun _ => by rw [rank_idx]; split <;> decide⟩
  rw [t.value_eq m, g.loaded m n (by unfold stripe; buoy t.tiny [f])]
  norm_num

/-! ### Pairs -/

lemma pair_tracks {j} (k : i ≠ j) : PairTest c (idx i) (idx j) where
  cross := t.cross k
  ahead := by
    by_cases m : j = 0
    · subst j; exact t.ahead_bridge k
    exact ahead_of_le_rank (by simp only [rank_idx, m, ↓reduceIte]; split <;> decide)
  concession := by intro h; simp [idx, role] at h; split at h <;> contradiction

lemma pair_arc {Y : Token} (i : Track) (arc : Y.role = .arc) :
    PairTest c (idx i) Y ∧ PairTest c Y (idx i) :=
  ⟨{
    cross := fun a b => t.cross_arch a b arc
    ahead := t.ahead_arch arc
    concession := fun _ h => by rw [arc] at h; contradiction
  }, {
    cross := fun b a => t.arch_cross a b arc
    ahead := ahead_of_le_rank (by rw [rank_idx, Token.rank, arc]; split <;> decide)
    concession := fun h => by rw [arc] at h; contradiction
  }⟩

variable (rim : Local c .rim) (fly : Local c .fly)
include rim fly

lemma pair {Y : Token} (rank : Y.rank ≤ (idx i).rank) (valid : Y.Valid) (k : idx i ≠ Y) :
    PairTest c (idx i) Y ∧ PairTest c Y (idx i) := by
  have tr (h : Y.role = .bridge ∨ Y.role = .mate) :
      PairTest c (idx i) Y ∧ PairTest c Y (idx i) := by
    obtain ⟨j, rfl⟩ := t.tracks h valid
    have n : i ≠ j := by rintro rfl; contradiction
    exact ⟨t.pair_tracks n, t.pair_tracks n.symm⟩
  have r : (Y.role.rank.val : ℤ) ≤ 7 := rank.trans (show _ ≤ 7 by rw [rank_idx]; split <;> decide)
  cases s : Y.role with
  | bridge => exact tr (.inl s)
  | mate => exact tr (.inr s)
  | arc => exact t.pair_arc i s
  | wall | pole => rw [s] at r; exact ((by decide : ¬_) r).elim
  | rim =>
    exact rim.disjoint s (by decide) (by decide) rank
      (fun _ a => (t.yr.away (t.center_aboard a)).2)
      (fun _ s _ _ m => (t.yr.away (t.aboard_walking s m)).2)
  | fly =>
    exact fly.disjoint s (by decide) (by decide) rank
      (fun _ a => (t.yr.away (t.center_aboard a)).1)
      (fun _ s _ _ m => (t.yr.away (t.aboard_walking s m)).1)

/-- Given also the obligations on our pencils (`Hops`, including
that their marches are drives), we fund our layers. -/
lemma funded {r} (k : r = .bridge ∨ r = .mate) (hops : Hops c r) :
    Funded c r where
  hops := hops
  slot h v := by obtain ⟨i, rfl⟩ := t.tracks (h.symm ▸ k) v; exact t.earns i
  located h v := by obtain ⟨i, rfl⟩ := t.tracks (h.symm ▸ k) v; exact t.located i
  pair h r v := by obtain ⟨_, rfl⟩ := t.tracks (h.symm ▸ k) v; exact t.pair rim fly r
  roof o := by
    rcases k with rfl | rfl
    · exact t.roof o
    unfold owner at o
    split at o
    · contradiction
    · split at o <;> contradiction

end Account

/-! ### Facing the wall

For the crossing with a later layer we supply here the music
from our tracks. In the white groove one is after the first split; thus
only mates are still exposed (when the rank is high enough).
With a split latitude nearby but not too near, movement tests at such
contacts are towards that split. Here we also line up our choice of vertical
cosine with the one being used for the wall.
-/

section

omit [Request] [Design] [Forecast] [Block] [Grain] [PiecerAll] [Peaks] [Tube] [Screen] [Iron]

lemma wall_lat {x} (h : 2 ≤ srad x) : Wall.lat x = y x := congrArg crownYK (Compass.vertical h)

lemma wall_dz [AxK.Theory] [GenericTheory] {h : Hall K} {x} (c : Compass h x) (v) :
    Wall.dz x v = dz x v := by
  refine difZ_congr (mem_nhdsZ.mpr ⟨0, fun u d => ?_⟩) v
  have k := (high_size.mpr (mem_disc.mp d)).abs_lt
    (ExactPrice.real (c := 0.01) (by norm_num)).low
  change |Room.Zones.ray u 3| = _
  rw [Compass.vertical (by klinear [k, c.radius, srad_lip u x])]
  rfl

end

namespace Geography

omit [Forecast] [Tube] [Screen] [Iron] [Peaks] [PiecerAll]

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
include g
variable {x : KV 4} {i : Track}

lemma white_lat (w : Wall.white h x) : Wall.lat x = y x := by
  apply wall_lat
  have p : 0 ≤ h.R x := le_trans (by norm_num) w.1.1
  rw [R_eq, le_div_iff₀ g.tiny.s_pos, zero_mul] at p
  klinear [p]

lemma white_edge (w : Wall.white h x) (a : Clear h wire i x) : badge h i x := by
  by_cases m : i = 0
  · subst i
    deckhand g [w.1, g.tight a, a.depth, board.floor_depth 0 (y_lat x) (h.R x),
      board.bank_all (y x)]
  exact a.edge m

lemma white_near (w : Wall.white h x) (a : Clear h wire i x) :
    |h.R x - Wall.ridge x| ≤ p ^ 3 := by
  rw [Wall.ridge, g.white_lat w, ← board.topK_zero]
  deckhand g [g.radial_tight a (g.white_edge w a), g.roof_diff x i 0]

omit g [Request] [Design] [Block] in
lemma split_direction (k : board.stretchK (y x) i) (m : K)
    (l : m = K.real board.y₁ ∨ m = K.real board.y₂) (a : |y x - m| ∈ Icc (2 * p) 0.0005) :
    (y x < m ∧ K.real (Board.launch i) + 0.0001 ≤ y x) ∨
    (m < y x ∧ y x ≤ K.real (Board.launch i) - 0.0001) := by
  rcases Board.tracks i with rfl | rfl | rfl | rfl <;>
    rw [Board.stretchK] at k <;> rw [Board.launch]
  all_goals
    klinear [show p = K.real board.p from rfl, k, l, a, p_small, p_pos, board.loc₁, board.loc₂]

end Geography

namespace Account
variable {L : Book} {c : Coupon} {μ : K} (t : Account L c μ)
include t

variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

section
variable {i : Track} {q : Query}
variable (a : Due c q (idx i)) (w : Wall.white c.y.hall q.x.2) (g : Wall.groove q.x.2)
include a w g

omit [ElemTheory] in
private lemma band {x} (s : Scope c.y.hall q x) :
    y x.2 ∈ Ioo 0.564 0.572 ∧ |y x.2 - y q.x.2| ≤ 1e-7 := by
  have n := t.nudge (t.center_aboard a) s.moves (by buoy t.tiny)
  rw [Wall.groove, t.white_lat w] at g
  buoy t.tiny [g, n.latitude]

lemma sings {x} (s : Scope c.y.hall q x) {v} (k : Wall.Wears c.y.hall x.2 v)
    (d) {α} (ha : α ∈ heights) : p ^ 45 ≤ (reply c (idx i) q).slope d α x v := by
  have e := t.echo a s d ha
  have o := t.aboard_at a s
  rw [t.white_edge w (t.center_clear a)] at e
  rw [Wall.Wears, Wall.loud, wall_dz (t.compass o)] at k
  exact t.singing o (t.band a w g s).1 k.1.1 k.1.2 k.2.1 k.2.2 e

variable (r : 8 ≤ q.rank)
include r

omit [ElemTheory] in
private lemma at_split : board.stretchK (y q.x.2) i ∧ i ≠ 0 := by
  have k := t.stretch (t.center_clear a) (t.white_edge w (t.center_clear a))
    (fun _ => t.void a.anchor (by rw [rank_idx]; split <;> omega))
  refine ⟨k, ?_⟩
  rintro rfl
  rw [Board.stretchK] at k
  rw [Wall.groove, t.white_lat w] at g
  buoy t.tiny [k, g]

lemma chorus {x} (s : Scope c.y.hall q x) {v} (k : Steer c.y.hall i x.2 v) :
    Wall.Chorus c.y.hall q x.2 v := by
  have o := t.aboard_at a s
  obtain ⟨b, j⟩ := t.band a w g s
  obtain ⟨u, l, e⟩ := t.choir o b k.toHelm
  rw [Wall.Chorus, Wall.loud, wall_dz (t.compass o), t.white_lat w]
  refine ⟨⟨u, l⟩, e, fun m y' h => ?_⟩
  have z := dz_bounds (t.compass o) (by klinear [b]) v
  unfold Ratio at z
  rw [mul_pos_iff]
  klinear [z, Geography.split_direction (t.at_split a w g r).1 m y' h, j, k.aims.low, k.aims.high]

end

lemma quartet {i : Track} {q} (w : Wall.white c.y.hall q.x.2)
    (a : Due c q (idx i)) : Wall.Quartet c (idx i) q where
  near := t.white_near w (t.center_clear a)
  sings g _ n _ k d _ h := t.sings a w g (t.nudge_scope n) k d h
  choir g r := by
    refine ⟨by simp [idx, role, (t.at_split a w g r).2],
      fun _ k => t.chorus a w g r (t.here q) (t.test.mp k), ?_⟩
    intro _ v s _ u m n
    exact t.chorus a w g r (t.nudge_scope n) (t.leads s m (t.clear_at a (t.nudge_scope n)))

lemma music : Wall.Music c where
  quartet w a k := by
    obtain ⟨_, rfl⟩ := t.tracks k a.valid
    exact t.quartet w a
  deep x w _ d := by
    have l : Strong c.y.hall (rail c.y) 0 x.2 := (t.chest (by klinear [w.1])
      (by rwa [Wall.ridge, t.white_lat w] at d)).1
    have v (i k) : value c (idx 0) i k x = 30 := (t.page i).strong l k
    refine ⟨fun i k => ⟨idx 0, rfl, t.valid _, by rw [v]; norm_num⟩, ?_⟩
    intro q a r n
    have b : Due c q (idx 0) :=
      ⟨t.valid _, r, a, x, n, false, .inl ⟨false, by simp, by rw [v]; norm_num⟩⟩
    buoy t.tiny [d, t.white_near w (t.clear_at b (t.nudge_scope n))]

end Account
end Mercury

end Crossings

/-!
## More applications of the corridor calculus

Crossing mates at single-day prices; recognition of cores;
geometry of top contacts.
-/

section Applications

open ZoomCalc.Cart

namespace Mercury

open AxK Bay Silo Zinc
open Room (Pin)

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube] [Zoom]

variable [PiecerAll]

namespace Page
open scoped RealLinear TrigBox

variable {L : Book} {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Page L h wire dw μ b)
include c
variable {i : Track} {x : Pin} {e : Bool} {q : KV 4}

/-! ### Entry into a mate exposed very close to its top edge -/

private lemma near [GenericTheory] (x : Pin) :
    ∀ᶠ x' in nhdsZ x, High (10 * b.slip.fee.deep) (x' - x) ∧
      size (x'.2 - x.2) ≤ h.d ^ s 650 := by
  obtain ⟨l, k⟩ := exists_low (pow_pos c.geo.tiny.d_pos (s 650)).ne'
  refine mem_nhdsZ.mpr ⟨max (10 * b.slip.fee.deep) l, fun z d => ?_⟩
  have d := mem_disc.mp d
  have e := (high_size.mpr (d.mono (le_max_right ..)).snd).abs_lt k
  rw [abs_of_pos (pow_pos c.geo.tiny.d_pos _)] at e
  exact ⟨d.mono (le_max_left ..), (le_abs_self _).trans e.le⟩

variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma mate_head (f : Fare b i x e q) (d : topD i b x.1 q ≤ p ^ 8) :
    |crownGap h i x.2| ≤ p ^ 7 :=
  by deckhand c.geo [(c.fare_paid f).margin, d, c.depths f.toSeat]

lemma mate_reading
    (m : i ≠ 0) (f : Fare b i x e q) (d : topD i b x.1 q ≤ p ^ 8)
    (open_ : 200 ≤ gate i b e x.1 q)
    (v : worth b i false x ∈ Icc 0 2) :
    worth b i false =ᶠ[nhdsZ x] fun z => L.D b i true z / b.slip.width.narrow - 50 := by
  apply (c.near x).mono
  rintro z ⟨dz, bx⟩
  have vv := (c.step_value (i := i) dz false).abs_lt ExactPrice.one.low
  obtain ⟨u, r, t⟩ := c.recover (show -70 < worth b i false z by klinear [v, vv])
  have a := c.fare_aboard f
  have n := c.geo.nudge a (c.geo.tiny.box_shift bx) (by buoy c.geo.tiny)
  have top := c.mate_head f d
  have eqn : worth b i false z = rate (L.D b i true z / b.slip.width.narrow) := by
    have bot : 80 * b.hall.d ^ s 272 ≤ botD i b z.1 r := by
      rw [c.hall]
      deckhand c.geo [c.depths t, sum_depths h i x.2, top, c.geo.progress_nudge a.margin n]
    have gate : 110 ≤ gate i b u z.1 r := by
      rw [c.gate_iff t _]
      deckhand c.geo [(c.gate_iff f.toSeat _).mp open_, c.geo.clearance_nudge n i]
    rw [c.val t, (c.data t true).1, c.award_badge gate true bot, ← mateE i b m z.1 r]
    rfl
  klinear (expand := [rate]) [eqn, v, vv]

open Plate (atTime atTime_self)

omit [IntegrationTheory] [ElemTheory] [GenericTheory] in
lemma track (m : Seat b i x e q) :
    HasDifZ (fun t => pin i b e x.1 (atTime q t)) (q 3) 1 (0, forward b i e x.1 q) := by
  have d := (c.shape i e x.1).track_dif (t := q 3) (q := q) (by rw [atTime_self]; exact m.slab)
  have d := d.comp (c.cart_holAt _)
  rw [(cart_dif _ _ _).difZ, atTime_self] at d
  exact (HasDifZ.const _).pair d

/-- Heading poleward on a mate, meeting a higher-numbered mate
near its top, well away from its ends. We don't need a coupon
reply to test the crossing there. On a low nonnegative contact
the worth agrees as a germ with a positive-slope affine transform of
its D field (no gate activation, no clipping; width constant
for mates). We're heading strictly in. -/
lemma rise {j e' q'} (m : i ≠ 0) (k : i < j)
    (f : Fare b i x e q) (g : Fare b j x e' q')
    (d : topD j b x.1 q' ≤ p ^ 8) (u : 200 ≤ gate j b e' x.1 q')
    (v : worth b j false x ∈ Icc 0 2) :
    ∃ z : K, 0 < z ∧
      HasDifZ (fun t => worth b j false (pin i b e x.1 (atTime q t))) (q 3) 1 z := by
  have a := c.fare_aboard f
  have nn := (lt_of_le_of_lt (Fin.zero_le _) k).ne'
  let vel := forward b i e x.1 q
  have pos : 0 < course x.2 vel := by
    rw [course, hand_wing, ← (c.frame f.toSeat).side m]
    exact lt_of_lt_of_le (by norm_num) (c.forward_pace f.toSeat).1
  have inw := c.geo.toward_roof a k.ne (c.forward_helm f)
    (by deckhand c.geo [c.mate_head g d, roof_depth h j x.2])
    (fun _ => pos) (fun k' => (k.not_gt k').elim)
  let fct := L.D b j true
  have fast : 0 < difZ fct x (0, vel) :=
    (pow_pos p_pos _).trans_le
      (c.geo.center_slope (c.fare_aboard g) inw (c.echoD g.toSeat true))
  let s := b.slip.width.narrow⁻¹
  have law : worth b j false =ᶠ[nhdsZ x] fun z => fct z * s - 50 := by
    simpa only [div_eq_mul_inv] using c.mate_reading nn g d u v
  have h : HolAt fct x := (c.fields g.toSeat true).1
  have h' : HolAt (worth b j false) x :=
    ((h.mul (.const s)).sub (.const _)).congr law.symm
  have z := ((((h.hasDifZ (0, vel)).mul (.const s)).sub (.const 50)).congr law.symm).difZ
  simp only [mul_zero, add_zero, sub_zero] at z
  refine ⟨difZ (worth b j false) x (0, vel), ?_, ?_⟩
  · rw [z]; exact mul_pos fast (inv_pos.mpr c.card.stamps.narrow.pos)
  have w := (c.track f.toSeat).comp (g := worth b j false) (by
    rw [atTime_self, f.pin_eq]
    exact h')
  rwa [atTime_self, f.pin_eq] at w

/-! ### Stronger cores -/

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma solid_depths (a : Strong h wire i x.2) (m : Seat b i x e q) :
    p ^ 40 ≤ topD i b x.1 q ∧ p ^ 40 ≤ botD i b x.1 q ∧ 300 ≤ gate i b e x.1 q := by
  deckhand c.geo [c.depths m, a.1, (c.gate_iff m 300).mpr a.2]

lemma strong_fare (a : Strong h wire i x.2) :
    ∃ e q, Fare b i x e q :=
  c.has_fare ((c.strong a false).ge.trans' (by norm_num))

/-- Near the ends or (mate only) near the bottom, we can charge
either the arch or the bridge. In the second case, we really have
a mate and are in robust coverage by the earlier bridge. -/
lemma boundary (f : Fare b i x e q)
    (k : gate i b e x.1 q ≤ 200 ∨ (i ≠ 0 ∧ botD i b x.1 q ≤ p ^ 10)) :
    (Front b x.2 ∧ gap b x.2 ≤ 1e4 * stripe b.hall) ∨
      i ≠ 0 ∧ Strong h wire 0 x.2 ∧
        ∃ u r, Fare b 0 x u r ∧
          p ^ 7 ≤ topD 0 b x.1 r ∧ p ^ 7 ≤ botD 0 b x.1 r ∧
          200 ≤ gate 0 b u x.1 r := by
  have o := c.fare_aboard f
  have eq : gap b x.2 = archGap h wire x.2 := by rw [gap, c.hall, c.cable]; rfl
  rcases le_total (archGap h wire x.2) (1e4 * stripe h) with a | a
  · left
    exact ⟨⟨c.geo.front o (by deckhand c.geo [a]), eq.symm ▸ o.gap,
      by rw [c.hall]; exact (c.geo.room o).2.1⟩,
      by rwa [eq, c.hall]⟩
  obtain ⟨m, s⟩ := c.geo.duty (i := i) (by deckhand c.geo [(c.fare_paid f).margin])
    (by deckhand c.geo [k, c.depths f.toSeat, c.gate_iff f.toSeat 300]) a
  have t : Strong h wire 0 x.2 :=
    ⟨by deckhand c.geo [s], by deckhand c.geo [a, zero_gate h wire x.2]⟩
  obtain ⟨u, r, w⟩ := c.strong_fare (x := x) t
  exact .inr ⟨m, t, u, r, w, by deckhand c.geo [s, c.depths w.toSeat, c.solid_depths t w.toSeat]⟩

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma hidden [Peaks] [Mounts] (m : Seat b 0 x e q) (d : p ^ 7 ≤ topD 0 b x.1 q) :
    h.R x.2 ≤ Zinc.peak x.2 - h.d ^ s 260 := by
  deckhand c.geo [d, c.depths m, roof_depth h 0 x.2, ridge_mid x.2, Crowned.mid_le x.2]

/-! ### Viewpoints at the top

Near the peak we occupy a rather small lap window in the chart,
close to the top edge. Conversely, given a near-top pose well
positioned (latitude), we can read gate, depths and valuation.
-/

open scoped ZoomCalc.Ferry in
omit c [Request] [Design] [Forecast] [Block] [Grain] [Tube] [PiecerAll]
  [ArcTheory] [IntegrationTheory] [ElemTheory] [AxK.Theory] [GenericTheory] in
private lemma lap_window {f : Plate} (a : f.Ready) {r} :
    |r| < (0.5671 : K) →
      |lapK (K.real f.pitch) r| ≤ 0.689 ∧
        (0.4898 < r → 0.569 ≤ lapK (K.real f.pitch) r) := by
  ferry [r] via [lap_reads]
  · intro r h
    constructor
    · unfold lap; trigbox [a.pitch, abs_le.mp h.le]
    · intro k; unfold lap; trigbox [a.pitch, show r ∈ Icc 0.4898 0.5671 by rlinear [h, k]]
  · exact a.pitchNear

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma viewpoint [Peaks] (g : Crowned h wire)
    (m : Seat b i x e q)
    (n : -(p ^ 17) ≤ Mercury.margin h i x.2)
    (k : Zinc.peak x.2 - p ^ 17 ≤ h.R x.2) :
    |q 2 - K.real (board.hi i)| ≤ p ^ 12 ∧
    |K.real (plate i).start + q 3| ≤ 0.69 ∧
    (i ≠ 0 → 0.568 ≤ K.real (plate i).start + q 3) := by
  obtain ⟨_, _, l, u⟩ := g.near (i := i) (x := x.2)
    (by buoy c.geo.tiny [k]) (by buoy c.geo.tiny [n])
  constructor
  · have t := c.top_approx c.tiny i x.1 q
    rw [c.hall] at t
    deckhand c.geo [t, n, k, c.depths m, g.dominates i x.2, roof_depth h i x.2]
  let r := Wing.sign e * run i b e x.1 q 3
  have a := c.shape i e x.1
  have d : |lapK (K.real (plate i).pitch) r - K.real (plate i).start - q 3| ≤ _ :=
    (a.pos m.slab).near (by decide : (3 : Fin 4) ≠ 1)

  have t := c.frame m
  have z := lap_window a.ready (r := r) ((t.abs.trans_le u).trans_lt (by norm_num))
  constructor
  · buoy c.tiny [z.1, d]
  intro hi
  have rx : r = y x.2 := t.pole hi
  buoy c.tiny [z.2 (by klinear [l, hi, rx]), d]

omit [ArcTheory] [IntegrationTheory] [ElemTheory] in
lemma lookout (e : Bool) (v : K) (sl : q ∈ (plate i).slab 0)
    (vis : board.viable i (q 2))
    (lat : |run i b e v q 3| ≤ 0.918)
    (sg : i ≠ 0 → 0.471 ≤ Wing.sign e * run i b e v q 3)
    (k : |q 2 - K.real (board.hi i)| ≤ 2 * p ^ 12) :
    Seat b i (pin i b e v q) e q ∧
      200 ≤ gate i b e v q ∧ p ^ 5 ≤ botD i b v q ∧ |topD i b v q| ≤ p ^ 11 := by
  have n : |topD i b v q| ≤ p ^ 11 := by buoy c.tiny [k, c.top_approx c.tiny i v q]
  obtain ⟨m, g, d⟩ := c.perch (x := pin i b e v q) sl rfl vis lat sg n
  exact ⟨m, g, d, n⟩

omit [ArcTheory] [IntegrationTheory] [ElemTheory] [AxK.Theory] [GenericTheory] in
lemma reading (m : Seat b i x e q) (g : 200 ≤ gate i b e x.1 q) (k : p ^ 5 ≤ botD i b x.1 q) :
    worth b i false x = rate (topD i b x.1 q / topE i b x.1 q) := by
  rw [c.val m, c.award_badge (le_trans (by norm_num) g) true ((le_trans (by buoy c.tiny) k))]
  rfl

end Page

variable [Peaks] [Iron] [Screen]

namespace Account
variable {L : Book} {c : Coupon} {μ : K} (t : Account L c μ)
include t

variable [AxK.Theory] [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

variable {i : Track} {q : Query}

omit [ElemTheory] in
lemma top_height (a : Due c q (idx i)) (h : q.high) :
    Zinc.peak q.x.2 - p ^ 17 ≤ c.y.hall.R q.x.2 := by
  have k := ((t.signal a).high h).1.2
  unfold crown gamma at k
  buoy t.tiny [k, (t.compass (t.center_aboard a)).cut]

omit [ElemTheory] in
lemma tight_scope (a : Due c q (idx i)) {x} (s : Scope c.y.hall q x)
    {d e z} (m : Seat (c.day d) i x e z) :
    (reply c (idx i) q).D d x ≤ p ^ 35 := by
  rw [t.D m, ← t.badge_scope (t.signal a) s]
  exact ((t.page d).tightD m (t.clear_at a s)).1.2

end Account

end Mercury

end Applications

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
