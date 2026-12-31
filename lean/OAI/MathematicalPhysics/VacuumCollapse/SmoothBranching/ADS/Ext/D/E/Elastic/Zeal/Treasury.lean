module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Blit.Albert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealLocketAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.OreSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Bank
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Spoke
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp

/-!
# Filling the treasury

The one-transaction theorem for compact transmission; F.D8 in the
ADS choke. See `Seam`.

* Transfer estimates from joint samples against the various incumbents,
  for aggregate payments. Derive the terms needed by our additive
  machinery.
* Attain the remaining bills (on individual rays) using the spoke
  payments at the pilot.
* Conclude by bank endgame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Profile pairs contain many curried arguments.

set_option synthInstance.maxSize 2048

noncomputable section
section
open scoped Stamp
open ZoomCalc Place Engine Engine.Kiln WageMac
open scoped ZoomCalc.Tablet

/-! ## Closure rules

A recipient should satisfy the complex bill criterion, with cost and
with price control also under change of incumbent.
-/

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

/-- Response pair. In some cases we want no veteran components. -/
structure Told (o : Office b) (j : ℕ) (testing : Prop) (r q : ℝ)
    (f g : Packet b.page) : Prop where
  bill : ComplexBill o j f
  price : Price q f
  lip : Price (q + r) (f - g)
  veteran : testing → keep (.veteran j) f = 0

namespace Told

-- For projections from IsLinearMap.

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable {o : Office b} {j : ℕ} {testing : Prop} {r q p : ℝ} {f f' g g' : Packet b.page}

theorem mono (h : Told o j testing r q f g) (e : p ≤ q) : Told o j testing r p f g :=
  ⟨h.bill, h.price.mono e, h.lip.mono (by gcongr), h.veteran⟩

variable (l : Latch o (.wage j true))
include l

theorem zero : Told o j testing r q 0 0 :=
  ⟨.zero l, .zero, by rw [sub_self]; exact .zero, fun _ => keep_zero _⟩

theorem add (h : Told o j testing r q f g) (k : Told o j testing r q f' g') :
    Told o j testing r q (f + f') (g + g') where
  bill := h.bill.add l k.bill
  price := h.price.add k.price
  lip := by rw [add_sub_add_comm]; exact h.lip.add k.lip
  veteran t := by rw [(linear_keep _).map_add, h.veteran t, k.veteran t, add_zero]

theorem smul (h : Told o j testing r q f g) {c : KC} (pc : Price p c) :
    Told o j testing r (p + q) (c • f) (c • g) where
  bill := h.bill.smul l c
  price := pc.smul h.price
  lip := by rw [← smul_sub, add_assoc]; exact pc.smul h.lip
  veteran t := by rw [(linear_keep _).map_smul, h.veteran t, smul_zero]

theorem twin (h : Told o j testing r q f g) :
    Told o j testing r q (companion f) (companion g) where
  bill := h.bill.twin l
  price := price_companion h.price
  lip := by rw [← linear_companion.map_sub]; exact price_companion h.lip
  veteran t := by rw [← l.companion_keep h.bill.cabin, h.veteran t, companion_zero]

variable {σ : Type} {f g : σ → Packet b.page}

theorem sum [Fintype σ] (h : ∀ i, Told o j testing r q (f i) (g i)) :
    Told o j testing r q (∑ i, f i) (∑ i, g i) := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero l
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add l (h i) ih

variable [GenericTheory] {R : Type} [Reps σ R] [Tabular σ]

theorem tab (pc : Price p (tabCard σ)) (hf : LiftsPacket f) (hg : LiftsPacket g)
    (h : ∀ i, Told o j testing r q (f i) (g i)) :
    Told o j testing r (p + q) (packetSum f) (packetSum g) where
  bill := ComplexBill.tab l (fun i => (h i).bill) hf
  price := price_packetSum pc hf fun i => (h i).price
  lip := by
    rw [← linear_packetSum.map_sub, add_assoc]
    exact price_packetSum pc (hf.sub hg) fun i => (h i).lip
  veteran t := by
    rw [(l.keep_law _).tab (fun i => (h i).bill.cabin) hf,
      show keep _ ∘ f = 0 from funext fun i => (h i).veteran t,
      linear_packetSum.map_zero]

theorem collect (pc : Price p (tabCard σ)) (hf : LiftsPacket f) (hg : LiftsPacket g)
    (h : ∀ i, Told o j testing r q (f i) (g i)) :
    Told o j testing r (p + q) (collected f) (collected g) :=
  let e := tab l pc hf hg h
  e.add l (e.twin l)

end Told

/-! ## Transferring estimates

Pair the coupon samples against the two incumbents. This pairing
enables treating the responses according to the closure rules above.
-/

variable {o : Office b} {j : ℕ} {u v : Packet b.page} {n : Node b.page}

theorem paid {f} (p : Fuse.Payment o j f) : ComplexBill o j f :=
  ⟨p.cabin, fun h => p.choke h, p.tt, p.host, p.off⟩

namespace Telling

open Engine.Kiln.Trade

variable {d : WageMac.Desk o n} {U : Set (Session o.a)}
variable {J : Tablet} {x : Pairing o.a n} {s : Session o.a}
variable {aw : Award o.a n J}

-- Both the W vectors and debt vectors are summed against the table.

def wVec (o : Office b) (aw : Award o.a n J) (s : Session o.a) (e : Edge n.kind)
    (u : Packet b.page) (a : Part → J) :=
  aw.W e (s, 0) a • WS o u n s 0 e (aw.line e (s, 0) a)

def kVec (o : Office b) (aw : Award o.a n J) (s : Session o.a) (i : Leg n.kind)
    (u : Packet b.page) (a : J) :=
  KS o u n s 0 i (aw.D i (s, 0) a) (aw.L i (s, 0) a)

variable (p : Prize d U x aw)
include p

omit [Place.Socket] in
theorem fit (e) (s a k) :
    Tender b n.date.val (aw.line e (s, 0) a k) :=
  p.fitL _ _ _ _

section
variable (h : Hours o) (hs : Admitted o.toJar n s)
include h hs

omit p in
theorem window (hu : Incumbent o n.date.val u) (T : Tablet) :
    Collier.Window o u n T (fun _ => s) (fun _ => 0) :=
  h.window T hu (fun _ => hs) (.const _) (.const _)

theorem lift_w (hu : Incumbent o n.date.val u) (e) :
    LiftsPacket (wVec o aw s e u) := by
  have lhs := window h hs hu (.of (Part → J))
  have terms := (lhs.w e (fit p e s) fun k => by
    have chart : Lifts (fun z : (Part → J) × KV 4 => ((s, (0 : Tags b)), z.1 k, z.2)) :=
      .pair (.const _) ((LiftsOn.id.fst.apply k).pair LiftsOn.id.snd)
    exact chart.post (p.liftL (dims.hit e k))).1
  exact (((LiftsOn.const (s, (0 : Tags b))).pair LiftsOn.id.fst).post (p.liftW e)).smul terms

theorem lift_k (hu : Incumbent o n.date.val u) (i) :
    LiftsPacket (kVec o aw s i u) :=
  ((window h hs hu J).k i (p.fitD i s 0)
    (((LiftsOn.const _).pair LiftsOn.id).post (p.liftD i))).2 (p.fitL i s 0)
      (((LiftsOn.const _).pair LiftsOn.id).post (p.liftL i))

end

variable {q r : ℝ} (px : Price q x)
local notation "testing" => Bright n x ∧ n.Fragile ∧ Fuse.Cold n.date.val u
include px

section
variable (w : Fuse.Wages o n s 0 u)
variable (c : Collier.Scale o u v n s 0 r)
include w c

-- If testing, a nonzero W forces a feature and so the wages on
-- a cold incumbent have no veteran effect.

theorem w_told (l : Latch o (.wage n.date.val true)) (e a) :
    Told o n.date.val testing r (q + -b.tiny)
      (wVec o aw s e u a) (wVec o aw s e v a) := by
  unfold wVec
  by_cases wz : aw.W e (s, 0) a = 0
  · rw [wz, zero_smul, zero_smul]
    exact .zero l
  have f := fit p e s a
  have ample := (c.w e f (fun _ => p.priceL _ _ _)).1
  refine Told.smul l ⟨paid (w.WS e f), ample.left, ample.gap, ?_⟩ (p.priceW (px.1 e) _ _)
  rintro ⟨bright, fr, cold⟩
  have feature : dims.Feature e := by
    by_contra hn
    have zero : x.1 e = 0 := funext fun i =>
      by_contra fun ne => hn (bright.2.1 _ i ne).1
    exact wz (zero_of_price fun _ => p.priceW (by rw [zero]; exact .zero) _ _)
  exact (w.cold e cold fr feature f).2

-- If testing, only the W vector matters.

theorem k_told (i a) :
    Told o n.date.val testing r (q - WageMac.fee b - b.tiny)
      (kVec o aw s i u a) (kVec o aw s i v a) := by
  have d := p.fitD i s 0 a
  have f := p.fitL i s 0 a
  have ample {q} (px : Price q x.2) :=
    (c.k i d (p.priceD px i (s, 0) a)).2 f (p.priceL _ _ _)
  refine ⟨paid (w.KS i d f), (ample px.2).left, (ample px.2).gap, fun t => ?_⟩
  have zero : kVec o aw s i u a = 0 := by
    refine zero_of_price fun r => ?_
    rw [← add_sub_cancel_right r b.tiny, ← add_sub_cancel_right (r + _) (WageMac.fee b)]
    exact (ample (by rw [t.1.2.2]; exact .zero)).left
  rw [zero, keep_zero]
end

variable (noon : Noon o n.date.val) (hn : n.Active n.date.val)
variable (payroll : Fuse.Payroll o) (h : Hours o)
variable (hb : Basket o.g n U)
variable (hu : Incumbent o n.date.val u) (hv : Incumbent o n.date.val v)
variable (diff : Price r (u - v))
include noon hn payroll h hb hu hv diff

-- Locations eligible; evaluating at tag zero using one joint award
-- for both prices.

theorem session [GenericTheory]
    (ru : Redeems d U x aw u) (rv : Redeems d U x aw v) (hs : s ∈ U) :
    Told o n.date.val testing r (q - 3 * WageMac.fee b)
      (d.pay u x (s, 0)) (d.pay v x (s, 0)) := by
  have card : Price (-WageMac.fee b) (tabCard (Part → J)) := by
    rw [tabCard_pi, Finset.prod_const, Finset.card_univ,
      show Fintype.card Part = Rung.order from ZMod.card dims.order]
    exact (p.card.pow _).mono (by eprice [b.yr.pos])
  have admit : Admitted o.toJar n s := ⟨noon.pos, hn, hb.eligible hs⟩
  have l := noon.latch
  have w := payroll.wages 0 admit (noon.bridge.cap hu)
  have c := h.scale hu hv diff admit 0
  rw [ru.pay _ _ hs, rv.pay _ _ hs]
  refine Told.add l (Told.sum l fun e => ?_) (Told.sum l fun i => ?_)
  · exact (Told.tab l card (lift_w p h admit hu e) (lift_w p h admit hv e)
      (w_told p px w c l e)).mono (by stamp_price b.yr.pos)
  · exact (Told.tab l (p.card.mono (show -WageMac.fee b ≤ _ by eprice [b.yr.pos]))
      (lift_k p h admit hu i) (lift_k p h admit hv i)
      (k_told p px w c i)).mono (by stamp_price b.yr.pos)

omit p in
theorem told [GenericTheory] (lic : Licensed d) (ok : OK n U x) :
    Told o n.date.val testing r (q - step b) (cash d u x) (cash d v x) := by
  classical
  obtain ⟨_, _, prize, redeem⟩ := lic.coupons.award hb ok {u, v} (by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hv'
    · exact hu
    · rw [Finset.mem_singleton.mp hv']; exact hv)
  -- Taken at tag zero.
  have lift {w} (hw : Incumbent o n.date.val w) :
      LiftsPacket (fun s => d.pay w x (s, 0)) :=
    ((LiftsOn.id.fst.pair (.const 0)).pair LiftsOn.id.snd).post ((lic.law hb).pay_lift hw ok)
  refine (Told.collect (q := q - 3 * WageMac.fee b) noon.latch noon.card
    (lift hu) (lift hv) fun s => ?_).mono (by stamp_price b.yr.pos)
  by_cases hs : s ∈ U
  · exact session prize px noon hn payroll h hb hu hv diff
      (redeem _ (Finset.mem_insert_self ..))
      (redeem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hs
  · rw [lic.coupons.mask hb ok hu _ hs, lic.coupons.mask hb ok hv _ hs]
    exact Told.zero noon.latch

end Telling

/-- We have the terms of the pilot upgrade. -/
theorem Licensed.terms [GenericTheory] {d : WageMac.Desk o n} (lic : Licensed d)
    (noon : Noon o n.date.val) (hn : n.Active n.date.val)
    (payroll : Fuse.Payroll o) (h : Hours o) : Terms d where
  toLicensed := lic
  add hb hu ox oy := by
    rw [cash, (lic.law hb).pay_add hu ox oy]
    exact collected_add _ _
  clears {U u x} hb ok hu bright cases := by
    rcases x with ⟨W, K⟩
    obtain rfl : K = 0 := bright.2.2
    refine (lic.law hb).miss_vanish hu ok.1 bright.2.1 fun s hs t e feat f hf => ?_
    have admit : Admitted o.toJar n s := ⟨noon.pos, hn, hb.eligible hs⟩
    have w := payroll.wages t admit (noon.bridge.cap hu)
    rcases cases with pilot | ⟨fr, cold⟩
    · exact funext (w.pilot e pilot feat hf)
    · exact funext (w.cold e cold fr feat hf).1
  terms hb ok px hu hv diff := by
    have t := Telling.told px noon hn payroll h hb hu hv diff lic ok
    exact ⟨t.bill.bill (real_collected _), t.price, t.lip.mono (by stamp_price),
      fun bright fr cold => t.veteran ⟨bright, fr, cold⟩⟩

/-! ## Attaining ray bills -/

namespace Accepts
open ScopeGlass

variable [Symbol.Boards] [ElemTheory] [Wire]
variable {D : Shift o j} {S : AddSubgroup (Packet b.page)} {L : AddSubmonoid (Packet b.page)}
variable {q : ℝ} (a : Accepts D S u L q) (k : Bank D S u)
include a k

-- The two child nodes pay. Charge the fee for taking a ray bill
-- and the costs of the split and the spoke payment to the
-- pilot upgrade.

theorem ray (lock : Locket o) (ha : b.ann.a ≠ 0) (hp : ∀ n, Prints o.a n)
    (mine : ∀ {n : Node b.page}, n.Active j → Ore.Mine o n)
    (r : Ray b.page) (hr : r.node.date.val < j)
    {g} (hg : Bill o j g) (single : keep (.singleton r) g = g)
    (pg : Price (share b j q r - handle o) g) :
    g ∈ L := by
  let d : Date b.page := ⟨j, Nat.lt_succ_of_le k.last⟩
  obtain ⟨f, split, hf⟩ := lock d r hr hg single pg
  rw [split]
  refine L.sum_mem (fun arm _ => ?_)
  let n := Node.kid r arm d hr
  have hn : n.Active j := ⟨rfl, .inr rfl⟩
  obtain ⟨pf, lf, how⟩ := hf arm
  have t := k.table hn
  obtain ⟨U, W, hb, ok, white, wage, played⟩ :=
    child k.venue (hp n) ha k.clasp (mine hn) t.coupons (fun bkt => t.law bkt) k.pilot
      (Node.prev_kid ..) rfl pf lf how
  have bright : Bright n (W, 0) := ⟨rfl, white, rfl⟩
  have cheap : Price (share b j q r - 20 * step b) W :=
    wage.mono (by
      have e : Ore.rubbing b + 10 * b.i 10 ≤ step b := by eprice [b.yr.pos]
      linarith only [e, k.handle_le, k.wide, step_pos b])
  rw [← funext played]
  unfold share at cheap
  split at cheap
  next later =>
    have fr : n.Fragile := ⟨r, arm, Node.prev_kid .., later⟩
    rw [sub_right_comm] at cheap
    exact a.fragile k hn hb ⟨ok, .zero⟩ bright fr ⟨cheap, .zero⟩
  · exact a.bright k hn hb ⟨ok, .zero⟩ bright ⟨cheap, .zero⟩

end Accepts

/-! ## Assembly -/

open ScopeGlass

section
variable [Symbol.Boards]

/-- Ingredients needed across the era. -/
structure Ready (o : Office b) : Prop where
  clasp : Clasp o
  venue : o.a.Venue
  wide : 100000000 * o.wide ≤ step b
  spans {j : ℕ} : 0 < j → j ≤ Rung.steps b.page → Bridge o j
  scales {j : ℕ} : 0 < j → j ≤ Rung.steps b.page → Scales o j
  payroll : Fuse.Payroll o
  hours : Hours o
  lock : Locket o
  radius : b.ann.a ≠ 0
  prints (n : Node b.page) : Prints o.a n
  mine (n : Node b.page) : 0 < n.date.val → (n.kind = .loom ∨ n.kind = .pair) → Ore.Mine o n
  desk (n : Node b.page) : 0 < n.date.val → (n.kind = .loom ∨ n.kind = .pair) →
    ∃ d : WageMac.Desk o n, Licensed d
  loom (n : Node b.page) : 0 < n.date.val → n.kind = .loom → ∃ S, Killing.Loom o n S
  issue : Blit.Tips o

theorem Ready.solves [GenericTheory] [FourierTheory] [Wire] [ElemTheory]
    (h : Ready o) : Solves o := by
  intro j pos last u fed f hf earnings
  have noon : Noon o j :=
    ⟨pos, last, h.spans pos last, h.clasp, h.venue, h.wide⟩
  have desk (n : Node b.page) (hn : n.Active j) :
      ∃ d : WageMac.Desk o n, Terms d := by
    obtain ⟨d, lic⟩ := h.desk n (noon.date hn) hn.2
    obtain rfl := hn.1
    exact ⟨d, lic.terms noon hn h.payroll h.hours⟩
  let D : Shift o j := ⟨fun hn => (desk _ hn).choose⟩
  let loom : Node b.page := .root (.loom ⟨j, Nat.lt_succ_of_le last⟩)
  obtain ⟨S, woven⟩ := h.loom loom pos rfl
  have k : Bank D S u :=
    ⟨noon, fun hn => (desk _ hn).choose_spec, fed, h.issue, h.scales pos last,
      loom, ⟨rfl, .inl rfl⟩, rfl, woven⟩
  refine k.finish ?_ hf earnings
  intro L q a g bg earns
  exact by_parts k.latch bg earns (fun b => a.base k b)
    (a.ray k h.lock h.radius h.prints (fun hn => h.mine _ (noon.date hn) hn.2))

end

end

section

open ZoomCalc Place Engine Engine.Kiln ScopeGlass Symbol G.Head

public theorem zeal
    [Request] [Design] [Forecast] [E.Size] [Socket] [Charter]
    [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
    [Binder] [ClaspTheory] [KilnLaw] [Archery] [OreVein]
    [BadgeTheory] [WageMac.Theory] [Killing.Theory] [LocketTheory] [Blit.Albert]
    [GenericTheory] [FourierTheory] [Wire] [ElemTheory] :
    Zeal := by
  constructor
  intro _ i z o h
  obtain ⟨_, _, cred⟩ := h.guide.sprite
  exact Ready.solves {
    clasp := h.clasp
    venue := cred.toVenue
    wide := by
      rw [h.guide.width]
      change _ ≤ i.y.f * i.y.page.v 223
      eprice [i.y.pos]
    spans := h.span.bridge
    scales := h.scales
    payroll := h.stock.toPayroll
    hours := h.hours
    lock := h.locket
    radius := h.guide.ready.regular.a.pos.ne'
    prints := BadgeTheory.prints cred rfl rfl
    mine := OreVein.mine h
    desk := by
      intro n pos kind
      obtain ⟨d, coupons, law⟩ := WageMac.Theory.desk h n pos kind
      exact ⟨d, coupons, law _⟩
    loom := Killing.Theory.loom h
    issue := Blit.Albert.tip h }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.zeal

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal
