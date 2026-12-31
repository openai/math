module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Whoso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealTitle

/-!
# Proof of classification

* `stock`: derive the Fuse interface given Policy, scene geometry
  and clasp.
* `license`: licensing (for building Policy). Wage sessions are in budget
  and have credentials at every tag. This includes that launches of
  individual positive-date keys pass the Slowness test.
* `base`: base issuance assumptions, independent of Policy.
* Label and currency identities (`moon_word` and `wage_` lemmas) at
  full transactions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Place Aurora
open scoped Classical
open ZoomCalc Finset

variable [Request] [Design] [Forecast] [Zoom] {m : Menu} {b : Book}

section

/-- Fresh launches pass the shear test, regardless of the spark.
A test ray sheared into the launch must have its positive date. Thus
it's not cut (young test), so neither its key nor its tick moves under the test. -/
public theorem sample [Wire] {j : Jar b} {k : Stem j.a}
    (hp : 0 < k.r.node.date.val) (f : Spark) :
    Aurora.Sample j (Pi.single k f) := by
  intro l u q i young _ _
  by_cases hp' : 0 < l.r.node.date.val
  · have hz := q.dir_of_not_cut (fun t h => (show 0 < l.r.node.date from hp').ne' (young t h))
    have hw (n) : l.shift q n = l := by
      refine Prod.ext rfl (Prod.ext rfl (funext fun idx => ?_))
      change l.r.shift _ _ (q.bump n l.r.node.job) l.x idx = _
      rw [q.ray_apply, hz, mul_zero, zero_mul, ite_self, add_zero]
    have hb : q.b l.word = 0 := by
      rw [Stem.word, q.b_rect (young.put l.x) rfl, Stem.page, sub_self, map_zero,
        zero_add, q.bond_put _ young, hz, zero_mul, ite_self]
    simp_rw [hb, zero_div, mul_zero, hw]
    exact Slow.const _
  · have miss (n) (h : l.shift q n = k) : False :=
      hp' (show 0 < (l.shift q n).r.node.date.val from h.symm ▸ hp)
    simp_rw [Pi.single_eq_of_ne (miss _) _, Pi.zero_apply, mul_zero]
    exact Slow.const _

theorem stem_lifts {a : Atlas b} {k : Stem a}
    (hk : ∀ i, IntK (k.x i)) :
    LiftsOn (fun z : Stem a × KV 4 => z.1 = k) {z | ∀ i, IntK (z.1.x i)} := by
  let U : Set (Stem a × KV 4) := {z | ∀ i, IntK (z.1.x i)}
  let Z (x : K) : J.Zed := if h : IntK x then ⟨x, h⟩ else 0
  have Zv {x} (h : IntK x) : (Z x).val = x := by simp [Z, h]
  let tag (l : Stem a) := (l.c, l.r, fun i => Z (l.x i))
  have lift : LiftsOn (fun z => tag z.1) U := by
    refine .pair (.fst (.fst .id)) (.pair (.fst (.snd (.fst .id))) (.pi fun i => ?_))
    rw [← J.Zed.lifts_val_iff]
    exact (LiftsOn.id.fst.snd.snd.apply i).congr fun _ h => (Zv (h i)).symm
  refine (lift.eq (.const (tag k))).congr fun z h => propext ⟨fun e => ?_, congrArg tag⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
  obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e2
  exact Prod.ext e1 (Prod.ext e2 (funext fun i =>
    (Zv (h i)).symm.trans ((congrArg J.Zed.val (congrFun e3 i)).trans (Zv (hk i)))))

public theorem contract [Wire] {j : Jar b} {s : Show j} {k : Stem j.a} {f : Spark}
    (hp : 0 < k.r.node.date.val)
    (lift : Lifts f)
    (shape : Spark.Shape b s.program.pad s.program.pulse s.widths
      (Spark.toll s.program k.r k.x) f)
    (fit : Spark.Fit s.program j.g s.widths k.c k.r k.x)
    (fare : s.Fare s.widths k) : s.Contract (Pi.single k f) := by
  let F : Kick j.a := Pi.single k f
  have eq {l} (ne : F l ≠ 0) : l = k :=
    by_contra fun h => ne (Pi.single_eq_of_ne h _)
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun ne => (eq ne).symm ▸ fare⟩, fun _ => sample hp f⟩
  · intro c r x ne
    obtain rfl := eq ne
    exact fit
  · intro c r x
    rw [Pi.single_apply]
    split
    · subst k
      exact shape
    · exact .zero
  · refine ((stem_lifts fit.budget.int).if_then_else (LiftsOn.id.snd.post lift)
      (.const 0)).congr fun z _ => ?_
    rw [Pi.single_apply]
    dsimp only
    split <;> rfl

end

open Trade

theorem not_delayed {n : Node b.page} (h : n.Active n.date.val)
    (j : Jar b) :
    ¬ ((day n).showing j).program.delay n.job = true := by
  intro d
  obtain ⟨kind, time⟩ := of_decide_eq_true d
  have early : n.job.date < n.date := by
    cases n using Node.cases with
    | root =>
      rcases kind with h'|h' <;> rcases h.2 with k|k <;> cases k.symm.trans h'
    | kid r arm t lt => exact r.node.birth.trans_lt lt
  exact (not_le_of_gt (show n.job.date.val < n.date.val from early)) time

theorem title_neg {j : Jar b} {p : Pod j} {r x} (t : p.Title r x) :
    p.Title r (-x) where
  wing := t.wing
  visible := neg_visible t.visible
  ne := neg_ne_zero.mpr t.ne
  budget := t.budget.neg
  bill := by
    rw [map_neg, map_neg, neg_mul]
    exact t.bill.neg

section
variable [Size] {o : Office b} {n : Node b.page} {s : Session o.a}

public theorem license [Wire] (scene : Scene o) (low : Low (b.i 2) b.cashUnit)
    (adm : Admitted o.toJar n s)
    (cost : ∀ ⦃f⦄, Tender b n.date.val f → ∃ r : ℝ, Price r f) :
    License o n s := by
  have h := adm.eligible
  have hf := scene.tariff.f
  have valid : (day n).Valid b := Node.wage_valid adm.pos
  have title (t i) : (s.pod n).Title (n.ray i) (key n s t i).x :=
    h.title_cap adm.pos adm.active.2 hf low t rfl
  refine ⟨h.right adm.pos adm.active.2,
    fun t i => title_neg (title t i), fun hr => h.title_parent adm.pos hf hr, title, ?_⟩
  intro t i f tender
  have T := title t i
  have late := not_delayed adm.active o.toJar
  refine ⟨show n.date.val ≤ n.date.val from le_rfl, T.visible, ?_, cost tender,
    contract adm.pos tender.lift ?_ ?_ ?_⟩
  · exact (s.cap_pay_head t (r := n.ray i) rfl).trans_ne one_ne_zero
  · rw [Spark.toll, ite_eq_right (fun d => late d.1)]
    exact tender.shape
  · exact ⟨h.works, h.booked, .inr (.inr (Nat.lt_succ_self _)), T.ne, T.visible,
      T.budget, fun d => (late d).elim⟩
  · exact (scene.admission valid).affordable.fare ⟨rfl, rfl⟩ h.works T.budget T.bill

end

open scoped ArrayFast

variable [Size] [Socket] {o : Office b} {e : Age}
  {u y : Packet b.page} {d : SeatPoint} {l : Label b.page}

/-! ## Occupied seats -/

public theorem admitted (cab : Cabin o e y)
    (int : CartInt l) (ne : y.seats d l ≠ 0) :
    (e.showing o.toJar).Admits d l := by
  by_contra no
  apply ne
  funext i j
  rw [Packet.seats, seat_entry]
  exact by_contra fun h => no ((cab.has i j).1.carries int h)

public theorem seated (ne : y.seats d l ≠ 0) :
    ∃ w, y d.1 (w, d.2.2) ≠ 0 := by
  by_contra! no
  apply ne
  simp only [Packet.seats, seat, no]
  exact fourierCoeffZ_zero _

public theorem word_eq (latch : Latch o e) (cab : Cabin o e y)
    (int : CartInt l) (ne : y.seats d l ≠ 0)
    {k} (p : (e.showing o.toJar).Speaks d k) (eq : l.1 = k.code) :
    l = k.word := by
  obtain ⟨w, f⟩ := seated ne
  have shut : ¬ (e.showing o.toJar).Open d.2.2 :=
    fun h => h.elim (fun s => s latch.late) (cab.vault f).2
  exact Prod.ext eq ((admitted cab int ne).copy shut (eq.symm ▸ p.entry))

section
variable (scene : Scene o) (latch : Latch o e)
include scene latch

public theorem decode (cab : Cabin o e y)
    (int : CartInt l) (ne : y.seats d l ≠ 0)
    {r} (ch : channel l.1 = .ray r) :
    ∃ k, (e.showing o.toJar).Speaks d k ∧ l.1 = k.code ∧ k.r = r := by
  unfold channel at ch
  split_ifs at ch with z single
  cases ch
  obtain ⟨c, j, y, ent⟩ := (admitted cab int ne).entry z
  obtain ⟨rfl, eq, p⟩ := (scene.admission latch.valid).grammar.single ent single
  exact ⟨_, p, eq.symm, rfl⟩

public theorem base (tier : Tier b e) (cap : Captain o e u) :
    Base o e u (Cold e.j u) where
  tone := (latch.off_eq_zero cap.cabin).mp cap.off
  seats {d l} int ne := by
    rcases (latch.keep_eq cap.cabin _).mp cap.kin d l int ne with core | ⟨r, ch, date⟩
    · change channel l.1 = .base at core
      unfold channel at core
      split_ifs at core with z
      exact .inl z
    obtain ⟨k, p, eq, rfl⟩ := decode scene latch cap.cabin int ne ch
    refine .inr ⟨k, p, eq, scene.strip_desk tier.valid (speaks_present p) ?_ tier.pos tier.last,
      not_le.mpr date, ?_⟩
    · have nz : (keep .rays u).seats d l ≠ 0 := by
        rw [latch.out_keep cap.cabin _ _ int, ite_eq_left (show _ ∈ Kin.rays from ⟨_, ch.symm⟩)]
        exact ne
      obtain ⟨_, f⟩ := seated nz
      exact cap.crop f
    · intro cold
      have v := (latch.keep_eq cap.cabin _).mp cold d l int ne
      rw [ch] at v
      rcases v with v | ⟨r, e, old⟩
      · cases v
      cases e
      exact old

end

/-! ## Companion and residue -/

omit [Size] [Socket] in
theorem valid {a : Atlas b} {j} {k : Stem a} (fr : Fresh j k.r)
    (vis : k.r.Visible k.x) (head : k.x (k.r.node.date, .head) ≠ 0) :
    (lot k).Valid j :=
  ⟨fr, fun h => by cases h; exact vis, fun h => by cases h; exact head⟩

theorem flip (la : Latch o e)
    {k} (h : Spent o e (lot k) y) :
    Spent o e (lot (k.c, k.r, -k.x)) (companion y) := by
  have f := h.chalet.cabin
  have cab := la.companion_law.closed f
  have van : off o (companion y) = 0 := by
    rw [la.off_companion f, h.off, companion_zero]
  refine ⟨⟨cab, la.companion_law.met f h.chalet.met,
    by rw [la.tt_companion f, h.chalet.tt],
    by rw [← la.companion_keep f, h.chalet.kin]⟩, van,
    ⟨(la.off_eq_zero cab).mp van,
      valid h.issued.valid.fresh (neg_visible h.issued.vis)
        (neg_ne_zero.mpr (h.issued.valid.head rfl)),
      h.issued.uncut, ?_⟩⟩
  intro d l int ne
  rw [la.out_companion f] at ne
  obtain ⟨k', p, eq, r, s⟩ := h.issued.seats int.neg
    (fun z => ne (by rw [z]; exact Matrix.map_zero _ (star_zero _)))
  have e := spotted_only r s
  subst k'
  refine ⟨(k.c, k.r, -k.x), ⟨p.active, neg_visible p.visible, neg_ne_zero.mpr p.ne,
    p.budget.neg, p.hit⟩, ?_, rfl, .inr rfl⟩
  change l.1 = wire (o.a.lane k.c k.job) (k.r.put (-k.x))
  rw [map_neg, map_neg]
  exact (neg_eq_iff_eq_neg.mp eq)

theorem residual (scene : Scene o) (la : Latch o e)
    (tier : Tier b e) (h : Chalet o e (.fresh e.j) y) (van : off o y = 0)
    (r) (fr : Fresh e.j r) : Spent o e ⟨r, none⟩ (keep (.singleton r) y) := by
  let k : Kin b.page := .singleton r
  have f := h.cabin
  have cab := (la.keep_law k).closed f
  have vz : off o (keep k y) = 0 := by rw [la.off_keep f, van, keep_zero]
  have sup := la.keep_keep f k
  refine ⟨⟨cab, (la.keep_law k).met f h.met, by rw [la.tt_keep f, h.tt],
    by rw [la.keep_comm f, h.kin]⟩, vz,
    ⟨(la.off_eq_zero cab).mp vz, ⟨fr, fun e => (by cases e), fun e => (by cases e)⟩,
      Scene.uncut tier.pos fr, ?_⟩⟩
  intro d l int ne
  have ch : channel l.1 = .ray r := (la.keep_eq cab _).mp sup d l int ne
  obtain ⟨_, p, eq, r⟩ := decode scene la cab int ne ch
  exact ⟨_, p, eq, r, .inl rfl⟩

/-! ## Reading pressure violations -/

variable {ι : Type}

/-- Alarm restrictions to any channel projection. -/
structure Heard (o : Office b) (e : Age) (u : Packet b.page)
    (v : ι → Packet b.page) (s : Finset ι) (k : Kin b.page) (y : Packet b.page) : Prop
    extends Alarm o e u v s y where
  latch : Latch o e
  off : off o y = y
  kin : keep k y = y

variable {v : ι → Packet b.page} {s : Finset ι} {k : Kin b.page}

theorem Observation.heard [Finite ι] (h : Observation o e u v s)
    (la : Latch o e) (k) :
    Heard o e u v s k (due o k (photo o u v s)) := by
  have ax := h.alarm
  have cz := la.pay_law.closed h.cabin
  unfold due
  generalize pay o (photo o u v s) = z at ax cz
  refine ⟨⟨(la.keep_law k).closed ax.cabin,
    by rw [la.tt_keep ax.cabin, ax.tt], ?_, ?_⟩,
    la, by rw [la.off_keep ax.cabin, la.off_off cz], la.keep_keep ax.cabin k⟩
  · intro d l int ne
    rw [la.out_keep ax.cabin k d int] at ne
    split at ne
    · exact ax.sees int ne
    · exact (ne rfl).elim
  · intro d L hear l int t
    rw [la.out_keep ax.cabin k _ int, la.out_keep ax.cabin k _ int]
    split
    · exact ax.hearing hear int t
    · rw [smul_zero]

namespace Heard

variable (h : Heard o e u v s k y)
include h

theorem mem (int : CartInt l) (ne : y.seats d l ≠ 0) : channel l.1 ∈ k :=
  (h.latch.keep_eq h.cabin _).mp h.kin d l int ne

theorem exists_flash (ne : y ≠ 0) :
    ∃ d l, channel l ∈ k ∧ Flash o e u v s d l := by
  by_contra no
  apply ne
  refine h.latch.ext h.cabin h.latch.zero fun d l int => ?_
  rw [seats_zero]
  exact by_contra fun ne => no ⟨_, _, h.mem int ne, h.sees int ne⟩

theorem restrict_zero (cut)
    (none : ∀ d l, channel l ∈ k → channel l ∈ cut → ¬ Flash o e u v s d l) :
    keep cut y = 0 := by
  refine h.latch.ext ((h.latch.keep_law cut).closed h.cabin) h.latch.zero fun d l int => ?_
  rw [h.latch.out_keep h.cabin _ _ int, seats_zero]
  split
  · exact by_contra fun ne => none _ _ (h.mem int ne) ‹_› (h.sees int ne)
  · rfl

end Heard

/-! ## Classification through minimum paying order -/

variable (scene : Scene o) (clasp : Clasp o) (policy : Policy o)

omit [Size] [Socket] in
theorem Tier.raw (tier : Tier b e) : e.stage = .late :=
  tier.valid.late.mpr tier.pos

include clasp in
theorem tierLatch (tier : Tier b e) : Latch o e :=
  clasp.latch tier.valid tier.raw

include scene clasp policy

theorem assessment [Wire] [Finite ι]
    (s : Finset ι) (g) (tier : Tier b e) (cap : Captain o e u)
    (sp : ∀ i, Spent o e (g i) (v i)) (size : #s ≤ dims.order) :
    Assessment o e u v s g := by
  have la := tierLatch clasp tier
  have obs := policy.observation s tier ⟨cap, fun i => (sp i).chalet⟩
  have dirs : Funded o e v s g := fun i _ => (sp i).issued
  have hu := base scene la tier cap
  have ev := tier.valid
  constructor
  · intro ne
    obtain ⟨_, _, ch, f⟩ := (obs.heard la _).exists_flash ne
    obtain ⟨_, p, rfl, fr⟩ := f.fresh_target scene ev ch
    obtain ⟨le, cold, get⟩ := f.missing scene ev hu dirs size p fr
    refine ⟨le, cold, fun eq spot => ?_⟩
    obtain ⟨_, _, finish, _⟩ := get eq.le spot
    exact ⟨_, _, _, finish.toAccord⟩
  · intro ne
    obtain ⟨_, _, ch, f⟩ := (obs.heard la _).exists_flash ne
    obtain ⟨eq, _, get⟩ := f.full scene ev hu.relax dirs size ch False.elim
    refine ⟨eq, fun spot => ?_⟩
    obtain ⟨_, _, _, accord, _⟩ := get spot
    exact ⟨_, _, _, accord⟩
  · intro cold many
    exact (obs.heard la _).restrict_zero _ (fun _ _ ch vet f =>
      (f.full scene ev hu dirs size ch (fun _ => vet)).2.1 cold many)
  · intro w p walk ne
    obtain ⟨d, eq, f⟩ := obs.bill walk ne
    obtain ⟨size, cold, get⟩ := f.full scene ev hu dirs size (.inl channel_zero) (fun _ => .inl channel_zero)
    refine ⟨size, cold, fun spot => ?_⟩
    obtain ⟨_, _, _, accord, pit⟩ := get spot
    refine ⟨_, _, _, accord, ?_⟩
    rw [← scene.geometry.aperture.level (p := p), ← eq]
    · exact scene.pit_depth ev pit
    · exact walk.2.high (by linarith only [scene.tariff.d])

theorem axial [Wire] (tier : Tier b e) (cap : Captain o e u) :
    off o (pressure o u) = 0 ∧
    ∀ ⦃p⦄, Walk b p → ∀ w, feeZ b (ticket o u - ticket o 0) w p = 0 := by
  have la := tierLatch clasp tier
  let v : Empty → Packet b.page := Empty.elim
  have obs := policy.observation (v := v) ∅ tier ⟨cap, fun i => i.elim⟩
  have no {d l} (f : Flash o e u v ∅ d l) : False := by
    have hu := (base scene la tier cap).relax
    have ev := tier.valid
    have funding : Funded o e v ∅ Empty.elim := fun i => i.elim
    have big : 1 < dims.order := by have := dims.big; omega
    have size : #(∅ : Finset Empty) ≤ dims.order := Nat.zero_le _
    have host : channel l ∈ Kin.host e.j := by
      rcases f.target with rfl | ⟨_, p, rfl⟩
      · exact .inl channel_zero
      refine .inr ⟨_, scene.channel_eq ev p, lt_of_not_ge fun fr => ?_⟩
      exact (not_le_of_gt big) (f.missing scene ev hu funding size p fr).1
    have eq : 0 = dims.order := (f.full scene ev hu funding size host False.elim).1
    omega
  constructor
  · have alarm := obs.alarm
    rw [photo, ite_eq_right Finset.not_nonempty_empty] at alarm
    exact la.ext alarm.cabin la.zero fun d l int => by
      rw [seats_zero]
      exact by_contra fun ne => no (alarm.sees int ne)
  · intro p walk w
    have bill := obs.bill (w := w) walk
    rw [billow, ite_eq_right Finset.not_nonempty_empty] at bill
    by_contra ne
    obtain ⟨_, _, f⟩ := bill ne
    exact no f

omit scene clasp policy

/-! ## Wage step -/

/-- Package the hypotheses on a session (for any tag). -/
structure Teller (o : Office b) (n : Node b.page) (sn : Session o.a) : Prop where
  scene : Scene o
  clasp : Clasp o
  policy : Policy o
  adm : Admitted o.toJar n sn

namespace Teller

variable {n : Node b.page} {sn : Session o.a} (T : Teller o n sn)
include T

theorem tier : Tier b (day n) :=
  ⟨Node.wage_valid T.adm.pos, T.adm.pos, Nat.le_of_lt_succ n.date.isLt⟩

theorem la : Latch o (day n) :=
  tierLatch T.clasp T.tier

theorem hu (cap : Captain o (day n) u) : Base o (day n) u (Cold n.date.val u) :=
  base T.scene T.la T.tier cap

theorem fit : sn.Fits n :=
  T.adm.eligible.fits

theorem nc : n.kind ≠ .cut :=
  Scene.uncut T.tier.pos (show n.date.val ≤ _ from le_rfl)

theorem cover (i : Leg n.kind) : ∃ e p, dims.hit e p = i := by
  have ns : n.kind ≠ .star := by rcases T.adm.active.2 with h|h <;> simp [h]
  obtain ⟨f, x, rfl⟩ := dims.leg_fill i T.nc ns
  exact ⟨dims.stitch f (false, x.1), dims.pointPart x, by rw [dims.hit_stitch, dims.atStripe_row]⟩

theorem lic : License o n sn :=
  T.policy.license T.adm

theorem pin : Pin o (sn.pod n) :=
  T.clasp.pin T.lic.right

theorem file (t i) : File o (sn.pod n) (n.ray i) (owed o n sn t i).x :=
  T.clasp.file T.lic.right (T.lic.title t i)

theorem reach :
    (sn.pod n).Reaches d ↔ Pit o (day n) d sn.cell n :=
  T.pin.active_iff.trans ⟨fun p => ⟨p.1, rfl, .inr (.inr (Nat.lt_succ_self _)), p.2⟩,
    fun p => ⟨p.active, p.wing.2.2⟩⟩

theorem speaks (pit : Pit o (day n) d sn.cell n) (t i) :
    ((day n).showing o.toJar).Speaks d (owed o n sn t i) := by
  have present : Present o (day n) d sn.cell (n.ray i) :=
    show n.ray i ∈ rays o (day n) d sn.cell from by
      rw [T.scene.pit_wing T.tier.valid pit]
      exact .inl rfl
  have title := T.lic.title t i
  exact ⟨present.active, title.visible, title.ne, title.budget, present.hit⟩

theorem choke (cab : Cabin o (day n) y)
    (hit : ∀ d l, CartInt l → y.seats d l ≠ 0 → (sn.pod n).Reaches d) :
    Choked o n.date.val y := by
  intro a z ne
  by_contra no
  have price (p) : Here z.2 p y := by
    rw [← add_sub_cancel_right p (handle o)]
    refine T.la.here cab _ _ fun a θ l int => ?_
    rw [show y.seats (a, θ, z.2) l = 0 from
      by_contra fun nz => no (T.pin.choke (d := (a, θ, z.2)) (hit _ _ int nz))]
    exact .zero
  exact ne (zero_of_price fun p => price p a z.1)

variable (cap : Captain o (day n) u)
variable {t : Tags b} {E : Edge n.kind} {p : Part} {i : Leg n.kind}

theorem draw (f : Packs o (sn.pod n) (owed o n sn t i).word y) :
    Drawn o n sn t i y := by
  have file := T.file t i
  have hret := T.la.keep_ret_tt f.cabin
  rw [f.tt] at hret
  refine ⟨⟨f.cabin, file.met f, f.tt, ?_⟩, ?_, f, T.choke f.cabin fun _ _ int ne => (f.supp int ne).2⟩
  · refine (T.la.keep_eq f.cabin _).mpr fun _ _ int ne => ?_
    rw [(f.supp int ne).1]
    exact ⟨_, file.channel, show n.date.val ≤ _ from le_rfl⟩
  · have earn := T.la.off_pure f.cabin T.lic.right.int f.tone
    rw [earn, ite_eq_right (show (sn.pod n).ζ ≠ 0 from T.fit.pos.ne'), hret]

theorem laid {d} (h : Draft o.toJar n sn d) (t i) :
    Drawn o n sn t i (lay o n sn t i d) :=
  T.draw ((T.file t i).cover h)

theorem pawn (f : Drawn o n sn t (dims.hit E p) y) :
    Pawn o (day n) sn.cell (n.ask E) (sn.pay n t) p y := by
  let i := dims.hit E p
  have cashEq : sn.pay n t ((n.ask E).node.date, .cash) = (sn.pod n).ζ := sn.pay_cash ..
  have issued : Issued o (day n) (lot (owed o n sn t i)) (sn.pod n).ζ y := by
    have title := T.lic.title t i
    refine ⟨f.packs.tone, valid (show n.date.val ≤ _ from le_rfl) title.visible ?_, T.nc, ?_⟩
    · exact neg_ne_zero.mpr ((sn.cap_pay_head t (r := n.ray i) rfl).trans_ne one_ne_zero)
    · intro d l int ne
      obtain ⟨rfl, reach⟩ := f.packs.supp int ne
      exact ⟨_, T.speaks (T.reach.mp reach) t i, rfl, rfl, .inr rfl⟩
  refine ⟨?_, fun int ne => T.reach.mp (f.packs.supp int ne).2⟩
  rw [cashEq]
  exact issued

theorem payment (h : Heard o (day n) u v s (.host n.date.val) y)
    (meet : ∀ d l, channel l ∈ Kin.host n.date.val → Flash o (day n) u v s d l →
      Pit o (day n) d sn.cell n) :
    Payment o n.date.val y :=
  ⟨h.cabin, T.choke h.cabin fun _ _ int ne =>
    T.reach.mpr (meet _ _ (h.mem int ne) (h.sees int ne)), h.tt, h.kin, h.off⟩

theorem pack
    (h : Heard o (day n) u v s (.fresh n.date.val) y)
    (goal : ∀ d k, Flash o (day n) u v s d k.code →
      ((day n).showing o.toJar).Speaks d k → Fresh n.date.val k.r →
      Credited o (day n) u v s d k (owed o n sn t i) (sn.pod n).ζ) :
    Packs o (sn.pod n) (owed o n sn t i).word y := by
  have row {d l} (int : CartInt l) (ne : y.seats d l ≠ 0) :
      l = (owed o n sn t i).word ∧ (sn.pod n).Reaches d ∧
      ∀ z, y.seats (north d z) l =
        KC.phase ((coin o d.2.2 l.1 + (sn.pod n).ζ*b.mz)*z) • y.seats d l := by
    have f := h.sees int ne
    obtain ⟨k, p, eq, fr⟩ := f.fresh_target T.scene T.tier.valid (h.mem int ne)
    rw [eq] at f
    obtain ⟨rfl, pit, L, hear, pay⟩ := goal d k f p fr
    refine ⟨word_eq T.la h.cabin int ne p eq, T.reach.mpr pit, fun z => ?_⟩
    rw [h.hearing hear int z, eq, pay]
  refine ⟨h.cabin, h.tt, ?_, fun int ne => ⟨(row int ne).1, (row int ne).2.1⟩⟩
  intro l int _ d z
  by_cases hz : y.seats d l = 0
  · rw [hz, smul_zero]
    by_contra ne
    have back := (row int ne).2.2 (-z)
    have inv : north (north d z) (-z) = d :=
      Prod.ext (by simp [north, Pi.single_neg]) rfl
    rw [inv, hz] at back
    exact smul_ne_zero (KC.phase_ne_zero _) ne back.symm
  exact (row int hz).2.2 z

include cap

theorem listen [Finite ι] (v : ι → Packet b.page)
    (dirs : ∀ i, Chalet o (day n) (.fresh n.date.val) (v i))
    {s : Finset ι} (ne : s.Nonempty) (k) :
    Heard o (day n) u v s k (due o k (jet o.rig u v s)) := by
  have heard := (T.policy.observation s T.tier ⟨cap, dirs⟩).heard T.la k
  rwa [photo, ite_eq_left ne] at heard

omit cap in
theorem repay (h : Heard o (day n) u v s (.fresh n.date.val)
      (due o (.fresh n.date.val) y))
    (goal : ∀ d k, Flash o (day n) u v s d k.code →
      ((day n).showing o.toJar).Speaks d k → Fresh n.date.val k.r →
      Credited o (day n) u v s d k (note sn.cell (n.ask E) (sn.pay n t) p)
        (sn.pay n t ((n.ask E).node.date, .cash))) :
    Repays o n sn t (dims.hit E p) y (redeem o n sn t (dims.hit E p) y) := by
  have eq : sn.pay n t ((n.ask E).node.date, .cash) = (sn.pod n).ζ := sn.pay_cash ..
  rw [eq] at goal
  have file := T.file t (dims.hit E p)
  have packs := T.pack (t := t) (i := dims.hit E p) h goal
  exact ⟨packs, file.open_pack packs, (file.roll_read packs).symm⟩

theorem played (t i) {f} (hf : Tender b n.date.val f) :
    Spent o (day n) (lot (key n sn t i)) (play o u n sn t i f) :=
  T.policy.spend T.tier cap (T.lic.prompt t i hf)

variable [Wire]

theorem dm {d} (hd : Draft o.toJar n sn d) (t i) :
    Repays o n sn t i (force o.rig u (lay o n sn t i d)) (DM o u n sn t i d) := by
  obtain ⟨E, p, rfl⟩ := T.cover i
  have f := T.laid hd t (dims.hit E p)
  refine T.repay (T.listen cap _ (fun (_ : Unit) => f.chalet) univ_nonempty _) ?_
  intro d k fl sp _
  exact fl.redeem T.scene T.tier.valid (T.hu cap) (T.pawn f) sp

theorem pair (f : Drawn o n sn t i y) {k z} (w : Spent o (day n) (lot k) z) :
    let duePair := due o (.host n.date.val) (jet o.rig u (fun h => bif h then y else z) univ)
    Payment o n.date.val duePair ∧ (duePair ≠ 0 → k = key n sn t i) := by
  obtain ⟨E, p, rfl⟩ := T.cover i
  have heard := T.listen cap (fun h => bif h then y else z)
    (by rintro (_|_); exact w.chalet; exact f.chalet) univ_nonempty (.host n.date.val)
  refine ⟨T.payment heard (fun _ _ ch fl =>
    (fl.pair T.scene T.tier.valid (T.hu cap) (T.pawn f) w.issued ch).1), fun ne => ?_⟩
  obtain ⟨_, _, ch, fl⟩ := heard.exists_flash ne
  exact (fl.pair T.scene T.tier.valid (T.hu cap) (T.pawn f) w.issued ch).2

theorem pledge (f : Drawn o n sn t i y) : Pledge o n sn t i u y := by
  obtain ⟨E, p, rfl⟩ := T.cover i
  refine ⟨?_, ?_, fun w => (T.pair cap f w).2⟩
  · by_contra ne
    obtain ⟨_, _, ch, fl⟩ :=
      (T.listen cap _ (fun (_ : Unit) => f.chalet) univ_nonempty _).exists_flash ne
    exact fl.not_host T.scene T.tier.valid (T.hu cap) (T.pawn f) ch
  · intro p walk w
    by_contra ne
    obtain ⟨_, _, fl⟩ := (T.policy.observation univ T.tier ⟨cap, fun _ => f.chalet⟩).bill walk ne
    exact fl.not_host T.scene T.tier.valid (T.hu cap) (T.pawn f) (.inl channel_zero)

section

variable (t E) {F : Part → Spark} (hf : ∀ p, Tender b n.date.val (F p))
include hf

omit [Wire] in
theorem plays (p) :
    Spent o (day n) (tab sn.cell (n.ask E) (sn.pay n t) p) (wSeeds o u n sn t E F p) :=
  T.played cap t _ (hf p)

omit [Wire] in
theorem wDirs (s) :
    Funded o (day n) (wSeeds o u n sn t E F) s (tab sn.cell (n.ask E) (sn.pay n t)) :=
  fun p _ => (T.plays cap t E hf p).issued

theorem wBack : Payment o n.date.val (WS o u n sn t E F) :=
  T.payment (T.listen cap _ (fun p => (T.plays cap t E hf p).chalet) univ_nonempty _)
    (fun _ _ ch fl => fl.back T.scene T.tier.valid (T.hu cap) (T.wDirs cap t E hf _) ch)

omit [Wire] in
theorem hole (p) : Heard o (day n) u (wSeeds o u n sn t E F) (univ.erase p)
    (.fresh n.date.val) (due o (.fresh n.date.val)
      (jet o.rig u (wSeeds o u n sn t E F) (univ.erase p))) :=
  T.listen cap _ (fun p => (T.plays cap t E hf p).chalet) (card_pos.mp (by
    rw [card_erase_of_mem (mem_univ p), card_part]; have := dims.big; omega)) _

theorem credit (p) (d) (k : Stem o.a)
    (fl : Flash o (day n) u (wSeeds o u n sn t E F) (univ.erase p) d k.code)
    (sp : ((day n).showing o.toJar).Speaks d k)
    (fr : Fresh n.date.val k.r) :
    Credited o (day n) u (wSeeds o u n sn t E F) (univ.erase p) d k
      (note sn.cell (n.ask E) (sn.pay n t) p) (sn.pay n t (n.date, .cash)) :=
  fl.owed T.scene T.tier.valid (T.hu cap) (T.wDirs cap t E hf _) T.nc (T.fit.dated t) sp fr

theorem wm (p) : Repays o n sn t (dims.hit E p)
    (jet o.rig u (wSeeds o u n sn t E F) (univ.erase p))
    (WM o u n sn t E F p) :=
  T.repay (T.hole cap t E hf p) (T.credit cap t E hf p)

omit T cap hf [Wire] [Size] [Socket] in
theorem parent (feat : dims.Feature E) :
    ∃ r arm, n.prev? = some (r, arm) := by
  have kind := dims.feature_kind feat
  cases n using Node.cases with
  | root job => cases job <;> cases kind
  | kid => exact ⟨_, _, rfl⟩

theorem pilot (z : u = 0) (feat : dims.Feature E) (p) :
    WM o u n sn t E F p = 0 := by
  suffices due o (.fresh n.date.val)
      (jet o.rig u (wSeeds o u n sn t E F) (univ.erase p)) = 0 by
    rw [WM, redeem, this, readTT_zero]
  by_contra ne
  obtain ⟨d, l, ch, fl⟩ := (T.hole cap t E hf p).exists_flash ne
  obtain ⟨k, sp, rfl, fr⟩ := fl.fresh_target T.scene T.tier.valid ch
  obtain rfl := (T.credit cap t E hf p _ _ fl sp fr).stem
  obtain ⟨r, arm, before⟩ := parent E feat
  have cp : (n.ask E).copy? = some r := by
    change (if dims.Feature E then n.prev?.map _ else none) = _
    rw [ite_eq_left feat, before]
    rfl
  refine fl.no_carry T.scene T.tier.valid (T.wDirs cap t E hf _) sp ?_
    ((sn.pay_head n t).trans_ne one_ne_zero) cp ?_
  · rw [z]
    intro _ _ _ _ _ _
    rw [seats_zero]
    exact (smul_zero _).symm
  · rw [T.fit.pays_parent t before]
    exact (T.fit.pair before).1

theorem cold (ic : Cold n.date.val u) (fr : n.Fragile) (feat : dims.Feature E) :
    (∀ p, WM o u n sn t E F p = 0) ∧
      keep (.veteran n.date.val) (WS o u n sn t E F) = 0 := by
  let lots := tab sn.cell (n.ask E) (sn.pay n t)
  have assess (s) : Assessment o (day n) u (wSeeds o u n sn t E F) s lots :=
    assessment T.scene T.clasp T.policy s lots T.tier cap (T.plays cap t E hf)
      ((card_le_card (subset_univ _)).trans card_part.le)
  have many (s) (size : 5 ≤ #s) : Many lots s := by
    have perilous (p) : (lots p).Peril :=
      peril T.fit t (i := dims.hit E p) ⟨fr, E, feat, dims.on_hit _ _⟩
    rw [Many, filter_true_of_mem (fun p _ => perilous p)]
    exact size
  have big := dims.big
  constructor
  · intro p
    have size : 5 ≤ #(univ.erase p) := by rw [card_erase_of_mem (mem_univ p), card_part]; omega
    have zero : due o (Kin.fresh (day n).j)
        (photo o u (wSeeds o u n sn t E F) (univ.erase p)) = 0 :=
      by_contra fun ne => ((assess _).fresh ne).2.1 ic (many _ size)
    rw [photo, ite_eq_left (card_pos.mp (lt_of_lt_of_le (by decide) size))] at zero
    change due o (Kin.fresh n.date.val) _ = 0 at zero
    rw [WM, redeem, zero, readTT_zero]
  · have z := (assess univ).cold ic (many _ (by rw [card_part]; omega))
    rw [photo, ite_eq_left univ_nonempty] at z
    exact z

end

theorem wages (t) : Wages o n sn t u where
  play := T.played cap t
  WM E _ p hf := T.wm cap t E hf p
  DM i _ hd := T.dm cap hd t i
  WS E _ hf := T.wBack cap t E hf
  KS i _ _ hd hf := (T.pair cap (T.laid hd t i) (T.played cap t i hf)).1
  pilot E _ z feat hf := T.pilot cap t E hf z feat
  cold E _ ic fr feat hf := T.cold cap t E hf ic fr feat

end Teller

include scene clasp policy

public theorem stock [Wire] : Stock o where
  toPolicy := policy
  lay t i _ adm hd := Teller.laid ⟨scene, clasp, policy, adm⟩ hd t i
  wages t _ adm cap := Teller.wages ⟨scene, clasp, policy, adm⟩ cap t
  base tier := base scene (tierLatch clasp tier) tier
  assess := assessment scene clasp policy
  pledge adm cap := Teller.pledge ⟨scene, clasp, policy, adm⟩ cap
  companion tier := flip (tierLatch clasp tier)
  residual tier := residual scene (tierLatch clasp tier) tier
  axial := axial scene clasp policy

end

open Place Aurora Trade
open ZoomCalc Finset

/-! ## Invoice balancing

On a non-cutting edge, use the total word (rectified code plus copy).
Both components kill the invoice. The toll of the invoice is exactly the
cash fee. This computes the payments of all the participants of a transaction,
up to possible carry to the predecessor.
-/

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

def wordMap (c : a.Cell) (j : Job b.page) : Slate b.page K →+ Ticket b.page :=
  ((wire (a.lane c j)).prod Slate.copy).toAddMonoidHom

lemma word_put (c : a.Cell) (r : Ray b.page) (x : Chit b.page K) :
    wordMap c r.node.job (r.put x) = Stem.word (a := a) (c, r, r.cap x) := by
  change _ = wordMap c r.node.job (r.put (r.cap x))
  rw [put_cap]

variable [Wire]

lemma word_sum (c : a.Cell) (h : Ask b.page) (nc : h.node.kind ≠ .cut)
    (x : Chit b.page K) :
    ∑ i, (leg c h x i).word = wordMap c h.node.job (h.carry x) := by
  have wi := Wire.law.invoice_in h x
  have van := Wire.law.rect_invoice h x
  have zero : wordMap c h.node.job (h.invoice x) = 0 := by
    apply Prod.ext (wire_eq_zero.mpr van)
    change Slate.copy _ = 0
    rw [Wire.law.wing_copy wi (z := 0) (fun _ g => (g rfl).elim) (by rw [van, map_zero]) nc,
      map_zero]
  rw [Ask.invoice_eq, map_sub, map_sum, sub_eq_zero] at zero
  rw [← zero]
  exact sum_congr rfl fun i _ => (word_put c (h.hit i) x).symm

/-- Full label balance on a star edge. -/
public lemma moon_word (c : a.Cell) (d : Date b.page) (p : Pixel b.page)
    (x : Chit b.page K) :
    ∑ i, (leg c (moon d p) x i).word = 0 := by
  have nc : (moon d p).node.kind ≠ .cut := by intro h; cases h
  have nf : ¬ dims.Feature (moon d p).edge := by
    intro e; cases dims.feature_kind e
  rw [word_sum c _ nc, Ask.carry, Ask.copy?, ite_eq_right nf]
  exact map_zero (wordMap c _)

variable {j : Jar b} {n : Node b.page} {s : Session j.a}
  (ok : Banked j.a) (hs : Admitted j n s) (t : Tags b) (e : Edge n.kind)

include hs

omit [Wire] in
lemma wage_nc : n.kind ≠ .cut := by
  rcases hs.active.2 with k|k <;> rw [k] <;> decide

lemma wage_word :
    ∑ i, (key n s t (dims.hit e i)).word =
      wordMap s.cell n.job ((n.ask e).carry (s.pay n t)) :=
  word_sum s.cell (n.ask e) (wage_nc hs) _

omit [Wire] in
include ok in
lemma wage_coin :
    (∑ i, let k := key n s t (dims.hit e i); j.a.coin s.cell k.r k.x) =
      s.cash * b.mz + tollMap j.a s.cell ((n.ask e).carry (s.pay n t)) := by
  have ch := ok.charge (n.ask e) (wage_nc hs) hs.eligible.works (s.pay n t)
  rw [Ask.invoice_eq, map_sub, map_sum, sub_eq_iff_eq_add,
    show s.pay n t _ = _ from s.pay_cash n t, mul_comm b.mz] at ch
  rw [← ch]
  exact sum_congr rfl fun i _ => (toll_put _ _ ((n.ask e).hit i) (s.pay n t)).symm

include ok

/-- Word sum and coin sum, non-feature case. -/
public lemma wage_plain (nf : ¬ dims.Feature e) :
    ∑ i, (key n s t (dims.hit e i)).word = 0 ∧
    (∑ i, let k := key n s t (dims.hit e i); j.a.coin s.cell k.r k.x) = s.cash * b.mz := by
  have zero : (n.ask e).carry (s.pay n t) = 0 := by
    rw [Ask.carry, Ask.copy?, ite_eq_right nf]; rfl
  rw [wage_word hs t e, wage_coin ok hs t e, zero, map_zero, map_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- Word sum and coin sum, feature case. -/
public lemma wage_feature (ft : dims.Feature e) {r arm} (par : n.prev? = some (r, arm)) :
    ∑ i, (key n s t (dims.hit e i)).word =
      Stem.word (a := j.a) (s.cell, r, s.parent) ∧
    (∑ i, let k := key n s t (dims.hit e i); j.a.coin s.cell k.r k.x) =
      s.cash * b.mz + j.a.coin s.cell r s.parent := by
  have co : (n.ask e).copy? = some r := by
    rw [Ask.copy?, ite_eq_left ft, show (n.ask e).node = n from rfl, par]; rfl
  have eq := wing_job (show r ∈ n.wing from .inr ⟨_, par⟩)
  have cy : (n.ask e).carry (s.pay n t) = r.put (s.pay n t) := by rw [Ask.carry, co]; rfl
  rw [wage_word hs t e, wage_coin ok hs t e, cy]
  rw [toll_put, ← eq, word_put, hs.eligible.fits.pays_parent t par]
  exact ⟨rfl, rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse
