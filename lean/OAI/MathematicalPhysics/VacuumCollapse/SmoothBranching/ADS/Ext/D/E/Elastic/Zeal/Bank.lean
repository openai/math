module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Blit.Albert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Killing.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Card
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherScales
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Mint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealTitle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealTagging
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp

/-!
# Add the payments before issuance

The F.D8 compact-transmission solve has to use additive responses.
These responses also need to come out of physical launches as one
answer. We give here the endgame reducing the issuance goal to
additive claims.

* We work with a bank (`Shift`): fixed choice of joint response
  desk per active node; this choice precedes even looking at the bill.
* `Accepts` is how we'll work with the problem. It lets us presume we
  can take advantage of solutions to better-priced problems. Our goal
  becomes a step's progress in the price, see `Bank.finish`.
* We show why this works. In particular desks dealing in different
  baskets can be added together. And we'll be able to follow through with
  the *one* issuance at each node; whatever price we get to doesn't
  need to be relaxed with number of steps or number of pieces.
* We also derive the pilot upgrade: based on price and coverage terms of
  the bank, our progress step may use in suitable cases even tag-zero
  session payments at the *pilot*. We include the case of cheaper
  transactions at fragile nodes. This gives a bridge to pilot solvability.
* We carry out the progress step for all core bills, using the
  loom solve, the Killing decomposition, and the linearized operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Profile pairs contain many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

open scoped Stamp

open ZoomCalc Place Engine Engine.Kiln WageMac
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

abbrev dock (b : Book) (j : ℕ) : ℝ := b.pay j 0.2
abbrev asking (b : Book) (j : ℕ) : ℝ := b.pay j (Rung.order + 0.396)
abbrev exchange (b : Book) (j : ℕ) : ℝ := b.pay j (Rung.order + 0.391)
abbrev step (b : Book) : ℝ := b.f * b.page.v 223

structure Salary (n : Node b.page) {a : Atlas b} (x : Pairing a n) : Prop where
  w (e) : Price (Blit.stipend b n e) (x.1 e)
  k : Price (b.pay n.date.val (Rung.order + 0.392)) x.2

/-- Acceptable slack during our solve. Keep the center in a fixed subgroup. -/
structure Forfeit (o : Office b) (j : ℕ) (S : AddSubgroup (Packet b.page))
    (g : Packet b.page) : Prop where
  bill : Bill o j g
  core : keep .core g = g
  mean : center g ∈ S
  pure : o.Free g

/-- Our desks at the active nodes. -/
structure Shift (o : Office b) (j : ℕ) where
  desk {n : Node b.page} (hn : n.Active j) : WageMac.Desk o n

variable {o : Office b} {j : ℕ}

section
variable {n : Node b.page} (d : WageMac.Desk o n)

structure Licensed : Prop where
  coupons : Coupons d
  law {U} : Basket o.g n U → Law d U

/-- Full joint response at tag zero (we'll need all tags in synthesis). -/
def cash (u : Packet b.page) (x : Pairing o.a n) : Packet b.page :=
  collected (fun s => d.pay u x (s, 0))

/-- The letters of a single white pair pilot. -/
def Bright (n : Node b.page) {a : Atlas b} (x : Pairing a n) : Prop :=
  n.kind = .pair ∧ White n x.1 ∧ x.2 = 0

/-- Local facts we'll need to upgrade pilot transactions.
A bright pilot at a fragile node doesn't affect the veteran channels
through an erased incumbent. -/
structure Terms : Prop extends Licensed d where
  add {U u x y} : Basket o.g n U → Incumbent o n.date.val u → OK n U x → OK n U y →
    cash d u (x + y) = cash d u x + cash d u y
  clears {U u x} : Basket o.g n U → OK n U x → Incumbent o n.date.val u →
    Bright n x → (u = 0 ∨ (n.Fragile ∧ keep (.veteran n.date.val) u = u)) → d.miss u x = 0
  terms {U x u v t r} : Basket o.g n U → OK n U x → Price t x →
    Incumbent o n.date.val u → Incumbent o n.date.val v → Price r (u - v) →
      Bill o n.date.val (cash d u x) ∧
      Price (t - step b) (cash d u x) ∧
      Price (t + r - step b) (cash d u x - cash d v x) ∧
      (Bright n x → n.Fragile → keep (.veteran n.date.val) u = u →
        keep (.veteran n.date.val) (cash d u x) = 0)
end

variable (D : Shift o j) (S : AddSubgroup (Packet b.page)) (u : Packet b.page)
variable (L : AddSubmonoid (Packet b.page))

/-- An additive guarantee: all bills at a price are covered. -/
def Covers (o : Office b) (j : ℕ) (L : AddSubmonoid (Packet b.page)) (q : ℝ) : Prop :=
  ∀ ⦃f⦄, Bill o j f → Earns b j q f → f ∈ L

/-- We may take advantage of payments at the actual incumbent, absorbing
any acceptable slack. -/
structure Ledger : Prop where
  slack {g} : Forfeit o j S g → -g ∈ L
  metric {c} : Soft o j c → Price (exchange b j) c → fx o j u c ∈ L
  paid {n : Node b.page} (hn : n.Active j) {U x} : Basket o.g n U → OK n U x →
    Salary n x → (D.desk hn).miss u x = 0 → cash (D.desk hn) u x ∈ L

/-- This is what we can assume in making progress to price q. -/
structure Accepts (q : ℝ) : Prop extends Ledger D S u L where
  start : asking b j ≤ q
  better : Covers o j L (q + step b)

omit [E.Size] [Place.Socket] in
theorem dock_nonneg (b : Book) (j : ℕ) : 0 ≤ dock b j := by
  have hp : 0 < b.f := by stamp_price b.yr.pos
  exact mul_nonneg (by norm_num) (mul_pos hp (Rung.fee_pos ..)).le

omit [E.Size] [Place.Socket] in
theorem step_pos (b : Book) : 0 < step b := by stamp_price b.yr.pos

/-- Working day. Includes packet machinery and daily fee allowances. -/
structure Noon (o : Office b) (j : ℕ) : Prop where
  pos : 0 < j
  last : j ≤ Rung.steps b.page
  bridge : Bridge o j
  clasp : Clasp o
  venue : o.a.Venue
  wide : 100000000 * o.wide ≤ step b

namespace Noon

variable (h : Noon o j)
include h

theorem handle_le : handle o ≤ step b := by
  unfold handle
  linarith only [step_pos b, h.wide]

theorem latch : Latch o (.wage j true) :=
  h.clasp.latch (Age.wage_valid h.pos h.last _) rfl

theorem pilot : Incumbent o j 0 := h.bridge.zero

theorem date {n : Node b.page} (hn : n.Active j) : 0 < n.date.val := hn.1.symm ▸ h.pos

theorem card : Price (-WageMac.fee b) (tabCard (Session o.a)) := by
  have hf : 0 < b.f := by stamp_price b.yr.pos
  exact (price_session hf h.venue.toSheetOK).mono (by eprice [hf])

end Noon

/-- The bank works with full licenses and can add and realize payments. -/
structure Bank : Prop extends Noon o j where
  table {n : Node b.page} (hn : n.Active j) : Terms (D.desk hn)
  satiety : Satiety o j u
  issue : Blit.Tips o
  scales : Scales o j
  loom : ∃ n : Node b.page, n.Active j ∧ n.kind = .loom ∧ Killing.Loom o n S

variable {D S u L}

namespace Salary
variable {n : Node b.page} {a : Atlas b} {x y : Pairing a n}
omit [E.Size] [Place.Socket]

theorem zero : Salary n (0 : Pairing a n) := ⟨fun _ => .zero, .zero⟩

theorem add (h : Salary n x) (k : Salary n y) : Salary n (x + y) :=
  ⟨fun e => (h.w e).add (k.w e), h.k.add k.k⟩

end Salary

theorem inc_at {n : Node b.page} (hn : n.Active j) (hu : Incumbent o j u) :
    Incumbent o n.date.val u := hn.1.symm ▸ hu

namespace Bank

/-- Amount payable at one node. -/
private structure Row (D : Shift o j) (u : Packet b.page) (n : Node b.page)
    (f : Packet b.page) : Prop where
  active (hn : n.Active j) :
    ∃ U x, Basket o.g n U ∧ OK n U x ∧ Salary n x ∧
      (D.desk hn).miss u x = 0 ∧ cash (D.desk hn) u x = f
  inactive : ¬ n.Active j → f = 0

/-- Overall result: payments to match the bill plus slack, with
residual through a cutoff r. -/
private def Match (D : Shift o j) (S : AddSubgroup (Packet b.page)) (u : Packet b.page)
    (r : ℝ) (f : Packet b.page) : Prop :=
  ∃ c g, ∃ F : Node b.page → Packet b.page, Soft o j c ∧ Price (exchange b j) c ∧ Forfeit o j S g ∧
    (∀ n, Row D u n (F n)) ∧ Price r (fx o j u c + (∑ n, F n) - f - g)

variable {n : Node b.page} {f g : Packet b.page} {r : ℝ}
variable (bkn : Bank D S u)
include bkn

theorem incumbent : Incumbent o j u := bkn.satiety.toIncumbent

/-! ## Basic closure for metric terms, slack and bills -/

section
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

omit bkn in
private theorem plank (hf : Soft o j f) : Plank o j f := ⟨hf.cabin, hf.met⟩

private theorem zero : Bill o j 0 := .zero bkn.latch

private theorem soft_zero : Soft o j 0 := ⟨bkn.zero, bkn.pilot.met, keep_zero _⟩

private theorem soft_add (hf : Soft o j f) (hg : Soft o j g) : Soft o j (f + g) := by
  have b := hf.toBill.add bkn.latch hg.toBill
  refine ⟨b, ⟨b.cabin.has, b.cabin.symm, fun a => ?_⟩,
    by rw [(linear_keep _).map_add, hf.core, hg.core]⟩
  rw [Pi.add_apply, Clock.osc_add]
  simpa only [zero_sub, sub_neg_eq_add] using
    (hf.met.sliced a).sub (Axis.Plan.Sliced.zero.sub (hg.met.sliced a))

private theorem fx_add (hf : Soft o j f) (hg : Soft o j g) :
    fx o j u (f + g) = fx o j u f + fx o j u g := by
  unfold fx due
  rw [bkn.bridge.raw.add (bkn.bridge.floor bkn.incumbent) (plank hf) (plank hg),
    (linear_pay _).map_add, (linear_off _).map_add, (linear_keep _).map_add]

private theorem slack_zero : Forfeit o j S 0 :=
  ⟨bkn.zero, keep_zero _, center_zero.symm ▸ S.zero_mem, .zero⟩

private theorem slack_add (hf : Forfeit o j S f) (hg : Forfeit o j S g) :
    Forfeit o j S (f + g) where
  bill := hf.bill.add bkn.latch hg.bill
  core := by rw [(linear_keep _).map_add, hf.core, hg.core]
  mean := by rw [linear_center.map_add]; exact S.add_mem hf.mean hg.mean
  pure := hf.pure.add hg.pure

private theorem slack (hf : Forfeit o j S f) : Slack o j f :=
  let ⟨_, _, _, loom⟩ := bkn.loom
  ⟨hf.bill, hf.core, fun p => loom.posterior p hf.mean, hf.pure⟩

variable {q : ℝ}

private theorem tight (hf : Bill o j f) (hg : Bill o j g)
    (p : Price (q + step b) (f - g)) :
    Bill o j (f - g) ∧ Earns b j q (f - g) :=
  let h := hf.sub bkn.latch hg
  ⟨h,
   p.mono ((sub_le_self _ (dock_nonneg ..)).trans (le_add_of_nonneg_right (step_pos b).le)),
   ((bkn.latch.keep_law _).price h.cabin p).mono
     (le_sub_iff_add_le.mpr (add_le_add_right bkn.handle_le _))⟩

private theorem weak (hf : Bill o j f) (hg : Bill o j g)
    (e : keep (.veteran j) f = keep (.veteran j) g) (p : Price (q - dock b j) (f - g)) :
    Bill o j (f - g) ∧ Earns b j q (f - g) :=
  ⟨hf.sub bkn.latch hg, p, by rw [(linear_keep _).map_sub, e, sub_self]; exact .zero⟩

end

/-! ## Matching -/

private theorem cash_add (hn : n.Active j) {U x y} (hb : Basket o.g n U)
    (hx : OK n U x) (hy : OK n U y) :
    cash (D.desk hn) u (x + y) = cash (D.desk hn) u x + cash (D.desk hn) u y :=
  (bkn.table hn).add hb (inc_at hn bkn.incumbent) hx hy

private theorem fx_zero : fx o j u 0 = 0 := by
  have h := bkn.fx_add bkn.soft_zero bkn.soft_zero
  rw [zero_add] at h
  exact (add_eq_left.mp h.symm)

private theorem row_zero : Row D u n 0 := by
  refine ⟨fun hn => ?_, fun _ => rfl⟩
  have he : Basket (a := o.a) o.g n ∅ := ⟨.const False, False.elim⟩
  refine ⟨∅, 0, he, .zero, .zero, ?_, ?_⟩
  · have h := ((bkn.table hn).law he).miss_add (inc_at hn bkn.incumbent) .zero .zero
    rw [zero_add] at h
    exact add_eq_left.mp h.symm
  · have h := bkn.cash_add hn he .zero .zero
    rw [zero_add] at h
    exact add_eq_left.mp h.symm

private theorem row_add (hf : Row D u n f) (hg : Row D u n g) :
    Row D u n (f + g) := by
  refine ⟨fun hn => ?_, fun hi => by rw [hf.inactive hi, hg.inactive hi, add_zero]⟩
  obtain ⟨U, x, hU, ox, sx, mx, rfl⟩ := hf.active hn
  obtain ⟨V, y, hV, oy, sy, my, rfl⟩ := hg.active hn
  have hb : Basket o.g n (U ∪ V) :=
    ⟨hU.lift.or hV.lift, fun h => h.elim hU.eligible hV.eligible⟩
  have hx : OK n (U ∪ V) x := ox.mono Set.subset_union_left
  have hy : OK n (U ∪ V) y := oy.mono Set.subset_union_right
  refine ⟨_, _, hb, hx.add hy, sx.add sy, ?_, bkn.cash_add hn hb hx hy⟩
  rw [((bkn.table hn).law hb).miss_add (inc_at hn bkn.incumbent) hx hy, mx, my, zero_add]

private theorem high (hf : Price r f) : Match D S u r f := by
  refine ⟨0, 0, fun _ => 0, bkn.soft_zero, .zero, bkn.slack_zero, fun _ => bkn.row_zero, ?_⟩
  rw [bkn.fx_zero, Finset.sum_const_zero, zero_add, sub_zero, zero_sub]
  exact hf.neg

private theorem add (hf : Match D S u r f) (hg : Match D S u r g) :
    Match D S u r (f + g) := by
  obtain ⟨c, f', F, hc, pc, hf', hF, pF⟩ := hf
  obtain ⟨d, g', G, hd, pd, hg', hG, pG⟩ := hg
  refine ⟨_, _, fun n => F n + G n, bkn.soft_add hc hd, pc.add pd, bkn.slack_add hf' hg',
    fun n => bkn.row_add (hF n) (hG n), ?_⟩
  rw [bkn.fx_add hc hd, Finset.sum_add_distrib, add_add_add_comm,
    add_sub_add_comm, add_sub_add_comm]
  exact pF.add pG

private def fund (r : ℝ) : AddSubmonoid (Packet b.page) where
  carrier := {f | Match D S u r f}
  zero_mem' := bkn.high .zero
  add_mem' := bkn.add

private theorem ledger (r : ℝ) : Ledger D S u (bkn.fund r) where
  slack {g} hg := by
    show Match D S u r _
    refine ⟨0, g, fun _ => 0, bkn.soft_zero, .zero, hg, fun _ => bkn.row_zero, ?_⟩
    rw [bkn.fx_zero, Finset.sum_const_zero, zero_add, zero_sub, neg_neg, sub_self]
    exact .zero
  metric {c} hc pc := by
    show Match D S u r _
    refine ⟨c, 0, fun _ => 0, hc, pc, bkn.slack_zero, fun _ => bkn.row_zero, ?_⟩
    rw [Finset.sum_const_zero, add_zero, sub_zero, sub_self]
    exact .zero
  paid {n} hn {U x} hU ox sx mx := by
    classical
    show Match D S u r _
    refine ⟨0, 0, fun m => if m = n then cash (D.desk hn) u x else 0,
      bkn.soft_zero, .zero, bkn.slack_zero, fun m => ?_, ?_⟩
    · dsimp only
      split
      · subst m
        exact ⟨fun _ => ⟨U, x, hU, ox, sx, mx, rfl⟩, fun h => (h hn).elim⟩
      · exact bkn.row_zero
    · rw [Fintype.sum_ite_eq', bkn.fx_zero, zero_add, sub_zero, sub_self]
      exact .zero

private theorem distribute {F : Node b.page → Packet b.page} (hF : ∀ n, Row D u n (F n)) :
    ∃ esc, Cleared o j u esc ∧ gross o j u esc = ∑ n, F n := by
  have each (n) : ∃ z : Cmd o.a n × Debt o.a n, n.Active j →
      Clear o u n z.1 z.2 ∧ collected (collect o u n z.1 z.2) = F n := by
    by_cases hn : n.Active j
    · obtain ⟨U, x, hU, ox, sx, mx, eq⟩ := (hF n).active hn
      obtain ⟨C, K', h, p⟩ := bkn.issue (bkn.date hn) hn.2 (bkn.table hn).coupons hU
        (inc_at hn bkn.incumbent) ox sx.w sx.k mx
      exact ⟨(C, K'), fun _ => ⟨h, (congrArg collected (funext p)).trans eq⟩⟩
    exact ⟨(0, 0), fun h => (hn h).elim⟩
  choose z hz using each
  refine ⟨z, fun n hn => (hz n hn).1, Finset.sum_congr rfl fun n _ => ?_⟩
  split
  · rename_i hn
    exact (hz n hn).2
  · rename_i hn
    exact ((hF n).inactive hn).symm

/-- Archimedean descent on prices. Start at a sufficient cutoff. -/
private theorem descend
    (progress : ∀ {L q}, Accepts D S u L q → Covers o j L q)
    (r : ℝ) : Covers o j (bkn.fund r) (asking b j) := by
  have pos : 0 < step b := by stamp_price b.yr.pos
  suffices aux : ∀ (n : ℕ) {q : ℝ}, asking b j ≤ q →
      r + b.pay j 0.2 ≤ q + n * step b → Covers o j (bkn.fund r) q by
    obtain ⟨n, hn⟩ := exists_nat_gt ((r + b.pay j 0.2 - asking b j) / step b)
    exact aux n le_rfl (sub_le_iff_le_add'.mp (((div_lt_iff₀ pos).mp hn).le))
  intro n
  induction n with
  | zero =>
    intro q _ h _ _ hf
    rw [Nat.cast_zero, zero_mul, add_zero] at h
    exact bkn.high (hf.weak.mono (le_sub_iff_add_le.mpr h))
  | succ n ih =>
    intro q lo h
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc] at h
    exact progress ⟨bkn.ledger r, lo, ih (lo.trans (le_add_of_nonneg_right pos.le)) h⟩

theorem finish (progress : ∀ {L q}, Accepts D S u L q → Covers o j L q)
    (hf : Bill o j f) (pay : Earns b j (asking b j) f) (r : ℝ) :
    ∃ c esc g,
      Soft o j c ∧ Price (exchange b j) c ∧
      Cleared o j u esc ∧ Slack o j g ∧ Price r (fx o j u c + gross o j u esc - f - g) := by
  have h : Match D S u r f := bkn.descend progress r hf pay
  obtain ⟨c, g, F, hc, pc, hg, hF, done⟩ := h
  obtain ⟨esc, ok, eq⟩ := bkn.distribute hF
  refine ⟨c, esc, g, hc, pc, ok, bkn.slack hg, ?_⟩
  rw [eq]
  exact done

end Bank

/-! ## Upgrading pilot payments

We really need to attain the payments amid the actual incumbent.
The gain our steps in bill price depend on is because of positive
prices on the incumbent. Still there is a risk of losing on a
cheap payment against a fragile channel: the needed gain depends
on the difference in prices when the wanted payment was fragile but
a leakage occurs at a veteran channel. We interpolate via an
erased incumbent, taking advantage of the extra gain on the last
change toward the actual incumbent.
-/

/-- Our lower target on the pilot prices (we may dock again for fragile).
We'll have room to get the necessary pilot transactions at such prices
when aiming at bills at price q. -/
abbrev basic (b : Book) (q : ℝ) : ℝ := q - 20 * step b

variable {n : Node b.page} {q : ℝ}

omit [E.Size] [Place.Socket] in
theorem fee_gap (b : Book) (j : ℕ) :
    b.hostFloor ≤ b.pay j 0.001 := by
  eprice [b.yr.pos, Rung.seed_le b.page j]

section
omit [E.Size] [Place.Socket]

theorem basic_floor (hq : asking b j ≤ q) :
    b.pay j (Rung.order + 0.392) ≤ basic b q := by
  have h : 20 * step b ≤ b.pay j 0.001 :=
    le_trans (by stamp_price b.yr.pos) (fee_gap b j)
  calc
    _ = asking b j - 4 * b.pay j 0.001 := by stamp_price
    _ ≤ q - 20 * step b :=
      sub_le_sub hq (le_trans (by stamp_price b.yr.pos) (mul_le_mul_of_nonneg_left h (by norm_num)))

theorem exchange_le (hq : asking b j ≤ q) : exchange b j ≤ basic b q :=
  calc
    _ = b.pay j (Rung.order + 0.392) - dock b j / 200 := by stamp_price
    _ ≤ _ := (sub_le_self _ (div_nonneg (dock_nonneg ..) (by norm_num))).trans (basic_floor hq)

namespace Salary
variable {a : Atlas b} {x : Pairing a n}

private theorem reduced :
    b.pay j (Rung.order + 0.192) = b.pay j (Rung.order + 0.392) - dock b j := by stamp_price

private theorem full (hn : n.Active j) (hq : asking b j ≤ q) (p : Price (basic b q) x) :
    Salary n x := by
  obtain ⟨rfl, _⟩ := hn
  have h := p.mono (basic_floor hq)
  refine ⟨fun e => ?_, h.2⟩
  unfold Blit.stipend
  split
  · rw [reduced]
    exact (h.1 e).mono (sub_le_self _ (dock_nonneg ..))
  · exact h.1 e

private theorem fragile (hn : n.Active j) (hq : asking b j ≤ q)
    (h : Bright n x) (frag : n.Fragile) (p : Price (basic b q - dock b j) x) :
    Salary n x := by
  obtain ⟨rfl, _⟩ := hn
  refine ⟨fun e => ?_, by rw [h.2.2]; exact .zero⟩
  intro w
  by_cases ne : x.1 e w = 0
  · rw [ne]
    exact .zero
  unfold Blit.stipend
  rw [ite_eq_left ⟨frag, (h.2.1 e w ne).1⟩, reduced]
  exact (p.1 e w).mono (sub_le_sub_right (basic_floor hq) _)

end Salary
end

namespace Accepts
variable (a : Accepts D S u L q) (k : Bank D S u)
include a k

/-- A difference paid for just by improved cover. -/
theorem gap {f g} (hf : Bill o j f) (hg : Bill o j g)
    (p : Price (q + 2 * step b) (f - g)) : f - g ∈ L :=
  let ⟨h, e⟩ := k.tight (q := q + step b) hf hg (p.mono (by stamp_price))
  a.better h e

variable {U : Set (Session o.a)} {x : Pairing o.a n}

/-- If the miss payment errs at high price, we can already use the cash.
Indeed, solve to correct the miss and let improved cover catch the cost. -/
private theorem close (hn : n.Active j) (hb : Basket o.g n U)
    (ox : OK n U x) (sx : Salary n x)
    (miss : Price (q + 5 * step b) ((D.desk hn).miss u x)) :
    cash (D.desk hn) u x ∈ L := by
  have hj := hn.1
  subst j
  have t := k.table hn
  have m := t.law hb
  have mo := m.miss_shape k.incumbent ox
  obtain ⟨y, oy, -, py, eq⟩ := m.solve k.incumbent ((firm_open n U).neg mo) miss.neg
  have sy := Salary.full hn a.start (py.mono (by stamp_price b.yr.pos))
  have add : cash (D.desk hn) u x + cash (D.desk hn) u y ∈ L := by
    rw [← k.cash_add hn hb ox oy]
    exact a.paid hn hb (ox.add oy) (sx.add sy) (by
      rw [m.miss_add k.incumbent ox oy, eq, add_neg_cancel])
  obtain ⟨by', cy, _⟩ := t.terms hb oy py k.incumbent k.incumbent
    (r := 0) (by rw [sub_self]; exact .zero)
  have sub := a.gap k k.zero by' (by rw [zero_sub]; exact cy.neg.mono (by stamp_price b.yr.pos))
  simpa only [zero_sub, add_neg_cancel_right] using L.add_mem add sub

/-- We can also get the cash from a sufficiently nearby incumbent where
the miss clears. -/
private theorem nearby (hn : n.Active j) (hb : Basket o.g n U)
    (ox : OK n U x) (sx : Salary n x)
    {v t r} (hv : Incumbent o j v) (p : Price t x)
    (miss : (D.desk hn).miss v x = 0)
    (diff : Price r (v - u)) (margin : q + 6 * step b ≤ t + r) :
    cash (D.desk hn) v x ∈ L := by
  have hj := hn.1
  subst j
  have m := k.table hn
  have due := (m.law hb).miss_lip k.incumbent hv ox p diff.sub_symm
  rw [miss, sub_zero] at due
  have paid := a.close k hn hb ox sx (due.mono <| le_trans
    (by stamp_price b.yr.pos)
    (sub_le_sub_right margin (WageMac.fee b)))
  obtain ⟨bv, -, lip, _⟩ := m.terms hb ox p hv k.incumbent diff
  have bu := (m.terms hb ox p k.incumbent hv diff.sub_symm).1
  have sub := a.gap k bv bu (lip.mono <| le_trans
    (by stamp_price b.yr.pos) (sub_le_sub_right margin _))
  simpa only [sub_add_cancel] using L.add_mem sub paid

theorem from_pilot (hn : n.Active j) (hb : Basket o.g n U)
    (ox : OK n U x) (miss : (D.desk hn).miss 0 x = 0) (p : Price (basic b q) x) :
    cash (D.desk hn) 0 x ∈ L :=
  a.nearby k hn hb ox (Salary.full hn a.start p) k.pilot p miss (r := b.hostFloor)
    (by rw [zero_sub]; exact k.incumbent.price.neg)
    (by stamp_price b.yr.pos)

theorem bright (hn : n.Active j) (hb : Basket o.g n U)
    (ox : OK n U x) (h : Bright n x) (p : Price (basic b q) x) :
    cash (D.desk hn) 0 x ∈ L :=
  a.from_pilot k hn hb ox ((k.table hn).clears hb ox (inc_at hn k.pilot) h (.inl rfl)) p

/-- Fragile case. The miss clears even through the erased incumbent. We
get the payment through that incumbent. Getting it through zero now only
involves weak errors. -/
theorem fragile (hn : n.Active j) (hb : Basket o.g n U)
    (ox : OK n U x) (h : Bright n x) (frag : n.Fragile)
    (p : Price (basic b q - dock b j) x) :
    cash (D.desk hn) 0 x ∈ L := by
  have jn := hn.1
  subst j
  obtain ⟨v, hv, full, diff⟩ := k.satiety.erase
  have m := k.table hn
  have miss := m.clears hb ox hv h (.inr ⟨frag, full⟩)
  have sx := Salary.fragile hn a.start h frag p
  have close : Price (dock b n.date.val + b.hostFloor) (v - u) :=
    diff.sub_symm.mono ((add_le_add_right (fee_gap b n.date.val) _).trans (by stamp_price))
  have paid := a.nearby k hn hb ox sx hv p miss close (by stamp_price b.yr.pos)
  have pv : Price b.hostFloor (0 - v) := by rw [zero_sub]; exact hv.price.neg
  obtain ⟨b₀, -, lip, e₀⟩ := m.terms hb ox p k.pilot hv pv
  obtain ⟨bv, -, -, ev⟩ := m.terms hb ox p hv k.pilot pv.sub_symm
  have er := (e₀ h frag (keep_zero _)).trans (ev h frag full).symm
  obtain ⟨br, pr⟩ := k.weak (q := q + step b) b₀ bv er (lip.mono (by stamp_price b.yr.pos))
  simpa only [sub_add_cancel] using L.add_mem (a.better br pr) paid

end Accepts

/-!
## Clearing core bills

At the core we can use the pilot linearized operator on compact
metric increments. We spend it twice: for the pure oscillations and
for the mean part of a metric correction arising at a loom.

* Core remainder, center in our group S: play the linearized solve
  on the pure oscillations. What remains is invisible in the pure
  tests; since its center is in S too, we have the required slack.
* Packed divergence-free bill: go via the loom transaction. Their
  discrepancy is also payable: the linearized image of a core
  compact bill. Indeed we can issue that image on the center alone,
  and we can pay the rest by the first step.
* Trade an arbitrary core bill for packed bills by Killing
  decomposition of its center; the discrepancy has center in S.
-/

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable {f g : Packet b.page}

namespace Bank

variable (k : Bank D S u)
include k

/-- Any compact raw stress (real, cabin) gives a bill by projection. -/
private theorem due_bill (hf : Cabin o (.wage j true) f)
    (snow : Snowline o j f) (real : companion f = f) :
    Bill o j (due o (.host j) f) := by
  have h := k.latch
  have t := h.pay_law.closed hf
  have w := h.off_law.closed t
  refine ⟨(h.keep_law _).closed w, ?_, ?_, h.keep_keep w _, ?_, ?_⟩
  · intro a z ne
    obtain ⟨_, _, ne⟩ := (h.keep_law _).origin w ne
    obtain ⟨_, _, ne⟩ := h.off_law.origin t ne
    obtain ⟨_, θ, ne⟩ := h.pay_law.origin hf ne
    exact snow (z := (θ, z.2)) ne
  · rw [due, h.tt_keep w, h.tt_off t, h.tt_pay hf]
  · rw [due, h.off_keep w, h.off_off t]
  · rw [due, h.companion_keep w, ← h.off_companion t, ← h.pay_companion hf, real]

private theorem fx_bill {v} (hv : Incumbent o j v) (hf : Soft o j f) :
    Bill o j (fx o j v f) :=
  let c := plank hf
  let e := k.bridge.floor hv
  k.due_bill (k.bridge.raw.cabinL e c) (k.bridge.choke e c (fun _ _ ne => hf.supp ne))
    (k.bridge.raw.realL e c hv.real hf.real)

private theorem cheaper {q L} (hl : Stop o (.wage j true) L)
    (hf : Cabin o (.wage j true) f) (p : Price q f) :
    Price (q - step b) (L f) :=
  (hl.price hf p).mono (sub_le_sub_left k.handle_le q)

private theorem gain (hf : Soft o j f) (p : Price (basic b q) f) :
    Price (q + 2 * step b) (fx o j 0 f - fx o j u f) := by
  have c := plank hf
  have h := k.latch
  have u₀ := k.bridge.floor k.pilot
  have u₁ := k.bridge.floor k.incumbent
  have paid := k.bridge.paid
  have delta := h.sub (paid.cabinL u₀ c) (paid.cabinL u₁ c)
  unfold fx due
  rw [← (linear_keep _).map_sub, ← (linear_off _).map_sub]
  have er : Price b.hostFloor (0 - u) := by rw [zero_sub]; exact k.incumbent.price.neg
  exact (k.cheaper (h.keep_law _) (h.off_law.closed delta)
    (k.cheaper h.off_law delta (paid.lipL u₀ u₁ c er p))).mono (by stamp_price b.yr.pos)

end Bank

/-- A core bill of price q. -/
private structure Central (o : Office b) (j : ℕ) (q : ℝ) (f : Packet b.page) : Prop
    extends Bill o j f where
  core : keep .core f = f
  price : Price q f

local notation "Φ" => libra o.rig

namespace Central

private theorem mono (hf : Central o j q f) {p} (hle : p ≤ q) :
    Central o j p f :=
  ⟨hf.toBill, hf.core, hf.price.mono hle⟩

private theorem soft (hf : Central o j q f) (met : Iceberg o j f) : Soft o j f :=
  ⟨hf.toBill, met, hf.core⟩

variable (k : Bank D S u)
include k

private theorem sub (hf : Central o j q f) (hg : Central o j q g) :
    Central o j q (f - g) :=
  ⟨hf.toBill.sub k.latch hg.toBill, by rw [(linear_keep _).map_sub, hf.core, hg.core],
    hf.price.sub hg.price⟩

private theorem middle (hf : Central o j q f) : Central o j (q - step b) (center f) :=
  ⟨hf.toBill.middle k.latch, k.latch.keep_core_center hf.cabin,
    k.cheaper k.latch.center_law hf.cabin hf.price⟩

private theorem mk_core (cab : Cabin o (.wage j true) f)
    (core : keep .core f = f) (offset : off o f = f)
    (snow : Snowline o j f) (real : companion f = f) (price : Price q f) :
    Central o j q f :=
  ⟨(ComplexBill.of_core k.latch cab (fun ne => snow ne) core offset).bill real, core, price⟩

private theorem lin (hf : Central o j q f) : Central o j (q - b.tiny) (Φ f) :=
  let l := k.scales
  let c := hf.cabin
  mk_core k (l.libra c) (l.core c hf.core) (l.off c hf.core hf.off)
    (l.snow c (fun _ _ ne => hf.supp ne))
    (by rw [← l.companion c, hf.real]) (l.price c hf.price)

/-- Projection trivial. -/
private theorem due_eq (hf : Central o j q f) : due o (.host j) f = f := by
  have pay : pay o f = f := by
    rw [← hf.core, k.latch.pay_keep hf.cabin, k.latch.keep_core_pay hf.cabin]
  rw [due, pay, hf.off, hf.host]

end Central

namespace Accepts

variable (a : Accepts D S u L q) (k : Bank D S u)
include a k

private theorem soft (hf : Central o j (basic b q) f) (met : Iceberg o j f) :
    Φ f ∈ L := by
  have h := hf.soft met
  have actual := a.metric h (hf.price.mono (exchange_le a.start))
  have gap := a.gap k (k.fx_bill k.pilot h) (k.fx_bill k.incumbent h) (k.gain h hf.price)
  have add := L.add_mem gap actual
  rwa [sub_add_cancel, fx, k.scales.force hf.cabin hf.core met, (hf.lin k).due_eq k] at add

variable [FourierTheory]

/-- Covers residuals without the mean problem. -/
private theorem residual (hf : Central o j (q - 16 * step b) f)
    (mean : center f ∈ S) : f ∈ L := by
  have r := (hf.mono (sub_le_self _ (step_pos b).le)).sub k (hf.middle k)
  have pure : center (f - center f) = 0 := by
    rw [linear_center.map_sub, k.latch.center_center hf.cabin, sub_self]
  obtain ⟨c, cab, core, offset, snow, real, pure_c, met, price, free⟩ :=
    k.scales.solve r.cabin r.core r.off (fun _ _ ne => r.supp ne) r.real pure r.price
  have hc := Central.mk_core k cab core offset snow real price
  have played := a.soft k (hc.mono (by stamp_price b.yr.pos)) met
  have t := hc.lin k
  have slack : Forfeit o j S (Φ c - f) := by
    refine ⟨t.toBill.sub k.latch hf.toBill, ?_, ?_, ?_⟩
    · rw [(linear_keep _).map_sub, t.core, hf.core]
    · rw [linear_center.map_sub, ← k.scales.center cab, pure_c, k.scales.zero, zero_sub]
      exact S.neg_mem mean
    · have h := free.sub (.center f)
      rwa [sub_sub, sub_add_cancel] at h
  simpa only [neg_sub, sub_add_cancel] using L.add_mem (a.slack slack) played

/-- Linearized core image. We only need an actual compact metric
increment for the center, so don't require full metric conditions. -/
private theorem lin (hf : Central o j (q - 10 * step b) f) : Φ f ∈ L := by
  have center_played := a.soft k ((hf.middle k).mono (by stamp_price b.yr.pos))
    (k.latch.met_center hf.cabin)
  have t := hf.lin k
  have rem : Φ f - center (Φ f) ∈ L := by
    apply a.residual k
    · exact (t.mono (by stamp_price b.yr.pos)).sub k
        ((t.middle k).mono (by stamp_price b.yr.pos))
    · rw [linear_center.map_sub, k.latch.center_center t.cabin, sub_self]
      exact S.zero_mem
  rw [k.scales.center hf.cabin] at center_played
  simpa only [sub_add_cancel] using L.add_mem rem center_played

end Accepts

/-! ## The loom -/

variable [GenericTheory]

private theorem Bank.gather (k : Bank D S u) (hn : n.Active j)
    {U} (hb : Basket o.g n U)
    {v : Session o.a → Packet b.page}
    (lv : LiftsPacket v)
    (mv : ∀ s ∉ U, v s = 0)
    (pv : Price q v)
    (fit : ∀ s ∈ U, Packs o (s.pod n) 0 (v s)) :
    Central o j (-WageMac.fee b + q) (collected v) ∧
      Φ (collected v) = collected (fun s => Φ (v s)) := by
  have hj := hn.1
  subst j
  have l := k.latch
  have point s : ComplexBill o n.date.val (v s) ∧ keep .core (v s) = v s := by
    by_cases hs : s ∈ U
    · have e := hb.eligible hs
      have pin := k.clasp.pin (e.right k.pos hn.2)
      exact ⟨packed_bill l pin e.fits.pos.ne' (fit s hs), packed_core l (fit s hs)⟩
    rw [mv _ hs]
    exact ⟨.zero l, keep_zero _⟩
  have bills s := (point s).1
  refine ⟨⟨ComplexBill.cash_in l bills lv,
    ComplexBill.keep_collection l bills lv (fun s => (point s).2),
    price_collected k.card lv pv⟩, ?_⟩
  have cab s := (bills s).cabin
  have h := l.tab cab lv
  rw [collected, k.scales.add h (l.companion_law.closed h), k.scales.companion h,
    k.scales.packetSum cab lv, collected]

namespace Accepts
variable [FourierTheory] (a : Accepts D S u L q) (k : Bank D S u)
include a k

/-- Playing a table of packed divergence-free bills. -/
private theorem packed (hn : n.Active j) (hk : n.kind = .loom)
    {U} (hb : Basket o.g n U)
    {v : Session o.a → Packet b.page}
    (lv : LiftsPacket v)
    (mv : ∀ s ∉ U, v s = 0)
    (pv : Price (q - 4 * step b) v)
    (fit : ∀ s ∈ U, Packs o (s.pod n) 0 (v s) ∧ divNom o.rig (v s) = 0) :
    collected v ∈ L := by
  have t := k.table hn
  obtain ⟨x, h, ok, px, miss, lh, mh, ph, fit_h⟩ :=
    (t.law hb).solve_loom hk lv mv fit pv
  have played := a.from_pilot k hn hb ok miss (px.mono (by stamp_price b.yr.pos))
  obtain ⟨bill, eq⟩ := k.gather hn hb lh mh ph (fun s hs => (fit_h s hs).1)
  have done := L.add_mem played (a.lin k (bill.mono (by stamp_price b.yr.pos)))
  rw [eq, cash, ← collected_add] at done
  have point : (fun s => (D.desk hn).pay 0 x (s, 0)) + (fun s => Φ (h s)) = v := by
    funext s
    by_cases hs : s ∈ U
    · exact (fit_h s hs).2
    rw [Pi.add_apply, mh s hs, mv s hs, k.scales.zero,
      t.coupons.mask hb ok (inc_at hn k.pilot) s hs, add_zero]
  rwa [point] at done

/-- Core bills. Trade for a packed bill and absorb a residual. -/
theorem base (hf : Bill o j f) (core : keep .core f = f)
    (pf : Price (q - handle o) f) : f ∈ L := by
  obtain ⟨n, hn, hk, loom⟩ := k.loom
  have hj := hn.1
  subst j
  have h : Central o n.date.val (q - step b) f :=
    ⟨hf, core, pf.mono (sub_le_sub_left k.handle_le _)⟩
  have m := h.middle k
  obtain ⟨_, v, hb, lv, mv, fit, pv, gap⟩ :=
    loom.split m.toBill (k.latch.center_center hf.cabin) m.price
  have bill := (k.gather hn hb lv mv pv fun s hs => (fit s hs).1).1
  have played := a.packed k hn hk hb lv mv (pv.mono (by stamp_price b.yr.pos)) fit
  have rem : f - collected v ∈ L := by
    refine a.residual k ((h.mono (by stamp_price b.yr.pos)).sub k
      (bill.mono (by stamp_price b.yr.pos))) ?_
    rw [linear_center.map_sub, ← neg_sub]
    exact S.neg_mem gap
  simpa only [sub_add_cancel] using L.add_mem rem played

end Accepts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal
