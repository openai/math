module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.KBrokerPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# The era and payment interfaces

`Credit.Theory` brings the era engine online. One can book a player
at will for one's ink, even before proving its reality etc. and even in the
small "trial run" configuration. A single player can service all variations
of the ink at the same lease (buyer's fee limits). Players pin down (and
warrant) the mechanically defined coefficients of `Cast`, so we don't have
to transport them across changes of lease.

Besides vertical integration for *actually using* the era engine, we
specialize payment (by the stereo trick) and after-mask thermal contracts
to our lease charges and stamps. This is needed for the leading response
calculation. The era also commutes with certain motions, even the ones that
require the ink to rotate as well.

`Credit.CentsTheory` is for the counting and dosing mechanism of
one-step payments in activation. Rather than attempting to derive the
efficacy of an individual purchase here, it proves that if we're buying a
whole load of things at once, we *do* get what we paid for each item.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open DSL ZoomCalc Crown Pen Set

variable [Request] [Design] [Forecast] [Zoom]

abbrev Lease.higher (l : Lease) (y : Year) : ℝ := l.u + y.x / y.menu.v 244.76

variable {p : Parcel}

def Board.Last (b : Board p) (i : b.plan.Leaf) : Prop :=
  Iic i.seat.packet = Iio b.seat.packet

abbrev Board.family (b : Board p) (i : b.plan.Leaf) (v : Unit → K) : Stave K :=
  (b.terrain.stage (0,v) i).lobby.stave i.cell

structure Board.Warm (e : Venue) (b : Board e.toParcel) (l : Lease)
    (i : b.plan.Leaf) (P : Score.Gr b.plan.tune (Stamp e.toParcel) ℕ Unit) : Prop where
  song {n Y} : n.size ≤ e.y.depth → P n Y →
    (∀ j, Clocks.Free (Iio i.seat.tile) (Y j)) →
    ∀ j x (θ : Clock Tuning.Key → Clocks b.plan.tune.key),
      (∀ X X', θ X i.seat.tile = θ X' i.seat.tile) →
      (∀ X, (e.film b l).total (θ X,x) = X) →
      Tuning.Song (e.tone (x.1 ())) e.badge (l.keys e.y) (l.air (x.1 ()))
        (e.charge n) x.2 (fun X => Y j (θ X,x))
  pose {n Y γ side z a} : n.size ≤ e.y.depth → P n Y →
    (∀ j, Clocks.Free (Iio i.seat.tile) (Y j)) →
    (e.film b l).Pose i.seat (b.family i) side
      (l.width e.y) (l.higher e.y) (4 * e.toll.charge) γ z a →
    ∀ j, Arc fun t => Y j (γ t)

section

variable [Press] [Chief]
variable {e : Venue} {b : Board e.toParcel} {l : Lease}

structure Troupe.Permit (t : Troupe e b l) (G : (e.agent b l).board.Stack)
    (f : Cast e b) : Prop where
  badge : t.Badge f
  built : t.user.Built 0 G
  rated : t.user.Rated 0
  use {w s} : b.Buys e l w s → t.user.Use (b.plays s)
  paid {s} : b.Buys e l (minimum e.y) s → ∀ p, t.user.WellPaid (b.plays s) p
  rays {w s} : b.Buys e l w s → f.Rays l s
  settles {w s} : b.Buys e l w s → t.user.Settles (b.plays s) univ
  mask {w s} : b.Buys e l w s → ∀ i, b.Last i →
    ∀ {u}, IsLowerSet u → i.seat.mask ∈ u → t.user.Settles (b.plays s) u
  warm (i) : b.Last i →
    b.Warm e l i ((e.agent b l).board.cuts G (Iio i.seat.packet))

end

class Theory [Press] [Chief] : Prop where
  admit : ∀ [Zoom] {e : Venue} {b : Board e.toParcel} {l} {f : Cast e b},
    f.Legal l → ∃ t G, Troupe.Permit (l := l) t G f
  spins : ∀ [Zoom] {e : Venue} {b : Board e.toParcel} {l} {f : Cast e b} {w s},
    f.Legal l → b.Buys e l w s → b.Reflects e s → f.Spins s
  dilation : ∀ [Zoom] {e : Venue} {b : Board e.toParcel} {l} {f : Cast e b} {w s},
    f.Legal l → b.Buys e l w s → f.Sun → f.Dilation s

namespace Cast.Legal
export Credit.Theory (admit spins dilation)
end Cast.Legal

namespace Venue

variable (e : Venue) (c : Year.Cell)

abbrev trialLeaf : (e.trial c).plan.Leaf :=
  ⟨.now, c, Finset.mem_singleton_self c⟩

theorem trial_unique (i : (e.trial c).plan.Leaf) : i = e.trialLeaf c := by
  rcases i with ⟨_ | _, d, h⟩
  · exact (Finset.notMem_empty d h).elim
  · exact Plan.Leaf.ext rfl (Finset.mem_singleton.mp h)

theorem trial_last : (e.trial c).Last (e.trialLeaf c) := by
  apply Subset.antisymm
  · exact Iic_subset_Iio.mpr ((e.trialLeaf c).lt_tone _)
  · intro i
    induction i using (e.trial c).plan.packetCases with
    | pen j => rw [e.trial_unique c j]; exact fun _ => self_mem_Iic
    | guest h => cases h
    | tone => exact fun h => (lt_irrefl (e.trial c).seat.packet h).elim

theorem trial_sun : (e.trialCast c).Sun := by intro h; cases h

variable {e}
variable {g : Visitor e.toParcel} {l : Lease} {s : OrderSheet e.y}

namespace Campaign

theorem legal (h : e.Campaign g l s) : (e.playCast g).Legal l :=
  standing_legal h.ok h.ready h.lease

variable [Press] [Chief] [Theory]

theorem spins (h : e.Campaign g l s) : (e.playCast g).Spins s :=
  h.legal.spins (h.buys h.legal.board) (h.reflects h.legal.board)

theorem turns (h : e.Campaign g l s) : Head.Turns e (e.earn g s) := h.spins.turns

theorem sharp (h : e.Campaign g l s) : Head.Sharp e l (e.earn g s) := by
  obtain ⟨_,_,ht⟩ := h.legal.admit
  exact (ht.rays (h.buys h.legal.board)).reply

end Campaign
end Venue

variable {e : Venue}

namespace Board

abbrev wallet (b : Board p) (i : b.plan.Leaf) (n : p.Index) :=
  n ∘ b.stamps.pen i

theorem stamp_ne (b : Board p) (i : b.plan.Leaf) (k j) :
    b.stamps.pen i k ≠ .soft j := by
  rcases i with ⟨_ | _, c, h⟩
  · cases b with
    | long => intro h; cases h
    | short => exact (Finset.notMem_empty _ h).elim
  · intro h; cases h

theorem loose (b : Board e.toParcel) {l s p i d} :
    (b.plays s).Loose (e.agent b l) p i d where
  tone _ _ {_} _ h := (h rfl).elim
  bed {m} _ h := by
    by_cases h0 : m = 0
    · subst m; rfl
    by_cases he : ∃ j, m = MI.basis (.soft j)
    · obtain ⟨j,rfl⟩ := he
      change b.wallet i _ = 0
      funext k
      exact (MI.basis_apply _ _).trans (ite_eq_right (b.stamp_ne i k j))
    · exact (h (e.series_off s (p.2 ()) h0 (not_exists.mp he))).elim

structure Allowance (b : Board p) (s : OrderSheet p.y) (w : Stamp p → ℝ) : Prop where
  soft (i v x) : Price (w (.soft i)) (s.soft i v x)
  pen (i : b.plan.Leaf) (v X) :
    Counter.Wage (i.year b.mileage) i.cell (b.panel s i v X) (w ∘ b.stamps.pen i)
  guest (j) : w (.guest j) ≤ minimum p.y

end Board

variable {b : Board e.toParcel} {l : Lease}
variable {f : Cast e b} {t : Troupe e b l}

theorem Cast.Legal.wage (h : f.Legal l) (v hv k) :
    Price (minimum e.y) ((f.single v hv).seed k) := by
  cases b
  · exact (h.ready hv).wage v k
  · cases hv

theorem Troupe.Badge.bill {s w} (h : t.Badge f) (hw : b.Allowance s w) (z) :
    t.user.Bill (b.plays s) z (e.agent b l).D w where
  down := h.basic.down
  through := Subset.rfl
  marked := {
    pen := fun i θ => hw.pen i (z.2 ()) (θ b.note)
    guest := fun hv k => by
      rw [h.assigned.single]
      exact (h.wage _ _ _).mono (hw.guest _)
  }
  bed {n} _ hn := by
    change Price _ (e.series s (z.2 ()) n)
    by_cases he : ∃ i, n = MI.basis (.soft i)
    · obtain ⟨i,rfl⟩ := he
      rw [e.series_soft, MI.weight_basis]
      exact fun x => Film.lift_price (hw.soft i (z.2 ()) x)
    · rw [e.series_off _ _ hn (not_exists.mp he)]; exact .zero
  tone _ _ _ _ := .zero

omit [Request] [Design] [Forecast] [Zoom] in
theorem weight_bill {N : ℕ} {σ : Type} [Finite σ] (s : Coin N → σ)
    (f : σ → ℝ) (b : Bool × Fin N) (neg : Bool) (r : ℝ)
    (h : ∀ coin : Coin N, coin.Wave = true → coin.batch = b → f (s coin) = r) :
    MI.weight f (billHead s b neg) = (if b.1 then 2 else 24) * r + f (s (.marker b neg)) := by
  rcases b with ⟨_ | _, b⟩
  · rw [billHead, weight_txnHead]
    change _ = 24 * r + f (s (.mark b neg))
    rw [Finset.sum_congr rfl (g := fun _ => r) fun j _ => h _ rfl rfl]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  · rw [billHead, weight_soloHead, h (.solo b false) rfl rfl, h (.solo b true) rfl rfl,
      ← two_mul]
    rfl

namespace Parcel
variable (p : Parcel)

theorem size_degree_le (c a neg) : MI.size (p.degree c a neg) ≤ 25 := by
  rw [degree]
  rcases a.batch with ⟨_ | _, b⟩
  · exact le_of_eq (size_txnHead ..)
  · exact (le_of_eq (size_soloHead ..)).trans (by decide)

theorem degree_nonzero (c a neg) : p.degree c a neg ≠ 0 := by
  intro h
  have := congrFun h (.now c (.marker a.batch neg))
  rw [degree, billHead_marker (Stamp.now_inj _), ite_eq_left ⟨rfl,rfl⟩] at this
  exact Nat.succ_ne_zero _ this

def trialFee (w : ℝ) : Stamp p → ℝ
  | .now c k => if k.Wave then p.y.batchFare c k.batch else w
  | _ => minimum p.y

theorem trialFee_marker (w c b neg) :
    p.trialFee w (.now c (.marker b neg)) = w := by
  rcases b with ⟨_ | _, b⟩ <;> rfl

theorem trialFee_degree (w c a neg) :
    MI.weight (p.trialFee w) (p.degree c a neg) =
      (if a.task.solo then 2 else 24) * p.y.fare c.rank false a.task.solo + w := by
  rw [degree, weight_bill _ _ _ _ (p.y.batchFare c a.batch), trialFee_marker]
  · rw [Year.batchFare, a.not_muted]
    rfl
  · intro coin hw hc; rw [trialFee, ite_eq_left hw, hc]

end Parcel

section

variable {c : Year.Cell} {a : Addr e.y} {F : Item e.y} {w : ℝ}

theorem Venue.test_allowance (g) (h : Item.Eligible e.desk l (e.gear c).tiled c a w F) :
    (e.trial c).Allowance (e.test g a F) (e.trialFee w) where
  soft _ _ _ := .zero
  guest _ := le_rfl
  pen i v X := by
    rw [e.trial_unique c i]
    change Counter.Wage e.y c (Item.ink a F v X) (e.trialFee w ∘ Stamp.now c)
    constructor
    · intro coin hw
      erw [Function.comp_apply, Parcel.trialFee, ite_eq_left hw]
      exact le_rfl
    · intro lane wing neg z
      erw [Function.comp_apply, Parcel.trialFee_marker]
      exact (h.ink lane wing neg).price v X z

theorem Troupe.Permit.test_bill [Press] [Chief] {t : Troupe e (e.trial c) l} {G}
    (ht : t.Permit G (e.trialCast c))
    (h : Item.Eligible e.desk l (e.gear c).tiled c a w F) (g z) :
    t.user.Bill ((e.trial c).plays (e.test g a F)) z
      (e.agent (e.trial c) l).D (e.trialFee w) :=
  ht.badge.bill (Venue.test_allowance g h) z

end

end

/-!
# Dosing

Era solver effect of issuing fresh pen-program markers. This is used to
pay a step of the compact correction iteration in the exterior construction
(physical and optical corrections). It expresses the effect in terms
of the **isolated** pen calculations needed to design a step. Prices
are nonarchimedean orders: higher means a smaller effect.

* `Bid.bed`: change in the unmodulated bed metric.
* `Award`: price of the change in effective Einstein density and optical
  Hamiltonian, and comparison with **leading response** `Bid.reward`.
  Also covers leakage (through movements in a full-era solution).
* `CentsTheory`: `Award` in a correction step; drive estimate to
  carry absence-of-waste conditions through such steps.

`brush` (`k = true`) is the optical correction phase of a small step;
the other phase is physical (also uses optical corrections).
-/

section

open ZoomCalc Pen

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {k : Bool}

namespace Bid
variable (b : Bid e k) {i : Fin e.y.steps} {s : OrderSheet e.y}

/-- Change of bed. -/
theorem bed (h : e.Fresh s i.val k) : (b.add i s).bed - s.bed = b.soft := by
  unfold OrderSheet.bed
  rw [b.add_root, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [b.add_soft, ite_eq_left rfl, h.soft i le_rfl, sub_zero]
  · intro j _ hj
    rw [b.add_soft, ite_eq_right hj, sub_self]
  · simp

end Bid

namespace Head

/-- Price on a set of base points. -/
structure WorthOn (v : K) (U : Set K4) (w : ℝ) (r : Head) : Prop where
  fst (x) : x ∈ U → Price w (r.1 v x)
  snd (z) : z.1 ∈ U → ExactPrice 0 z.2 → Price w (r.2 v z)

/-- Vanishing, over a set of base points; energy-momentum in the zone. -/
structure Vanishes (v : K) (U : Set K4) (r : Head) : Prop where
  fst (x) : x ∈ U → r.1 v x = 0
  snd (z) : z.1 ∈ U → ExactPrice 0 z.2 → r.2 v z = 0

omit [Request] [Design] [Forecast]
variable {v : K} {U : Set K4} {w : ℝ} {r s : Head}

theorem Worth.on (h : Worth w r) : WorthOn v U w r :=
  ⟨fun x _ => h.fst _ x, fun z _ => h.snd _ z⟩

theorem WorthOn.zero : WorthOn v U w 0 := Worth.zero.on

theorem WorthOn.add (h : WorthOn v U w r) (k : WorthOn v U w s) :
    WorthOn v U w (r+s) :=
  ⟨fun x h' => (h.fst x h').add (k.fst x h'),
    fun z h' hz => (h.snd z h' hz).add (k.snd z h' hz)⟩

theorem WorthOn.sum {ι : Type} {t : Finset ι} {f : ι → Head}
    (h : ∀ i ∈ t, WorthOn v U w (f i)) : WorthOn v U w (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem Vanishes.on (h : Vanishes v U r) : WorthOn v U w r := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [h.fst x hx]
    exact Price.zero
  · intro z hx hz
    rw [h.snd z hx hz]
    exact Price.zero

theorem Vanishes.zero : Vanishes v U 0 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Vanishes.add (h : Vanishes v U r) (k : Vanishes v U s) : Vanishes v U (r+s) :=
  ⟨fun x hx => (congrArg₂ (·+·) (h.fst x hx) (k.fst x hx)).trans (zero_add _),
    fun z hx hz => (congrArg₂ (·+·) (h.snd z hx hz) (k.snd z hx hz)).trans (zero_add _)⟩

theorem Vanishes.sum {ι : Type} {t : Finset ι} {f : ι → Head}
    (h : ∀ i ∈ t, Vanishes v U (f i)) : Vanishes v U (∑ i ∈ t, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Head

/-- Worst promised price of an actual step. -/
def wageFloor (y : Year) (d : ℝ) (k : Bool) : ℝ :=
  if k then d - y.x * c 159
  else d - y.x * c 168

/-- Extract leading coefficients for a step's issues.
One head for each hot issue (the two signs **jointly**);
both signed heads separately for the others; and the soft head. -/
def proceeds (e : Venue) (i : Fin e.y.steps) (k : Bool) (f : e.Index → Head) : Head :=
  (∑ x : Part e k, e.select x.cell (x.addr i) f) + f (MI.basis (.soft i))

variable [Press] [Chief]

abbrev Bid.change (b : Bid e k) (r : Visitor e.toParcel)
    (s : OrderSheet e.y) (i : Fin e.y.steps) : Head :=
  e.earn r (b.add i s) - e.earn r s

open Head

/-- Price of a change to full effective density and optical Hamiltonian.
`reward` sums isolated **nominal** heads and bare linear soft response.
`proceeds` sums the **actual** heads (tighter estimate). -/
structure Award (b : Bid e k) (r : Visitor e.toParcel)
    (s : OrderSheet e.y) (i : Fin e.y.steps) (d : ℝ) : Prop where
  change : Worth (wageFloor e.y d k) (b.change r s i)
  main : Worth (d + e.y.x * c 174) (b.change r s i - b.reward i)
  residual : Worth (d + e.y.f * e.y.menu.v 221)
    (b.change r s i - proceeds e i k ((e.playCast r).coeff (b.add i s)))
  /-- Leakage due to operations in the next-year pens, if the exterior
  region is preserved against readings by every other pen. -/
  leak {v U} : e.Guard v U false → b.Screened v U →
    WorthOn v U (d + e.z.cheap 0 / 2) (b.change r s i)
  /-- Exact localization in a better guarded region. -/
  stay {v U} : e.Guard v U true → b.Screened v U → Vanishes v U (b.change r s i)

/-- Canvas guard allowing the use of `Bid.Idles` in a pen at the point x. -/
def Venue.Padded (e : Venue) (c : Year.Cell) (v : K) (x : K4) : Prop :=
  ∀ f z a, (e.stave c v).Face f z a → ((e.stave c v).wing f).hit z a = x →
    0.85 ≤ ((e.stave c v).wing f).canvas a

/-- Billing the step and keeping track of driving. -/
class CentsTheory : Prop where
  /-- Effect of issuing an eligible step on fresh channels. -/
  award : ∀ [Zoom] {e : Venue} {r l s i k d} {b : Bid e k},
    e.Campaign r l s → e.Fresh s i.val k → 52 * e.y.p e.j ≤ d →
    b.Funded l i d → Award b r s i d
  /-- Keeping `Pale` through the update. In the last alternative,
  `Idles` is used only in active pens, where `Padded` is needed. -/
  pale : ∀ [Zoom] {e : Venue} {l i k d} {b : Bid e k}
    {s : OrderSheet e.y} {q c v x X},
    e.OK → l.Good e.y e.j → b.Funded l i d →
    (c ∈ e.active e.j →
      k = true ∨ q ≤ d - 3 * e.y.p e.j ∨ b.Idles v x ∧ e.Padded c v x) →
    (e.snap c v).Pale q (s.ink c v X) (e.drum c) x →
    (e.snap c v).Pale q ((b.add i s).ink c v X) (e.drum c) x

end

/-! ## Obtaining permits -/

open ZoomCalc DSL Crown Pen

variable [Request] [Design] [Forecast] [Zoom]
variable {e : Venue} {b : Board e.toParcel} {l : Lease}
variable {f : Cast e b} {t : Troupe e b l}
variable {s : OrderSheet e.y}
namespace Troupe.Badge

theorem stereo [Press] (ht : t.Badge f) (hu : t.user.Use (b.plays s)) :
    t.user.Stereo (b.plays s) where
  licensed := ht.licensed
  booking := ht.booking
  playsUse := hu
  ports := fun _ _ _ => rfl
  stage := fun _ _ _ _ => rfl
  single := by
    intro h i j v
    rw [ht.assigned.single, ht.assigned.single]
  guest := by
    intro h i j v
    funext θ
    rw [ht.assigned.pilot, ht.assigned.pilot]
  tone := fun _ _ _ _ _ => rfl
  plays := fun _ _ _ => rfl
  ether := Venue.ether_fixed

theorem quiet (ht : t.Badge f) : t.user.Quiet :=
  fun _ _ _ h => ht.fine.fixed h.1

theorem after [Press] [Chief] (ht : t.Badge f) {i} (hi : b.Last i) :
    t.user.After i where
  mast := fun _ _ _ => rfl
  quiet := by
    intro _ _ _ h d g _ hg
    rw [hi, Score.Board.cuts, pre_eq h] at hg
    exact ht.pre_fixed hg

theorem paid [Press] (ht : t.Badge f) (hs : b.Buys e l (minimum e.y) s) (p) :
    t.user.WellPaid (b.plays s) p := by
  let q := (e.agent b l).meter
  have hq : q.m.z.netDues ≤ minimum e.y :=
    q.net_le.trans ht.basic.meter.ok.mileage.dues
  refine ⟨?_, ?_⟩
  · refine {
      cap := fun _ h => h
      symmetric := fun {n} _ => hs.symmetric _ n
      pen := fun i θ lane u v z => (hs.pays i p θ lane u v z).mono hq
      guest := ?_
      tone := fun _ _ _ _ => .zero
    }
    intro hv j
    rw [ht.assigned.single]
    exact (ht.wage _ _ _).mono hq
  · intro n _ hn
    change Price (q.target n.size) (e.series s (p.2 ()) n)
    by_cases he : ∃ i, n = MI.basis (.soft i)
    · obtain ⟨i,rfl⟩ := he
      rw [e.series_soft, MI.size_basis]
      have hq' : q.target 1 ≤ q.m.z.netDues := by
        refine (q.dues_n Nat.one_pos).trans ?_
        rw [Nat.cast_one, one_mul]
        exact sub_le_self _ q.w_pos.le
      exact fun x => (Film.lift_price ((hs.soft i).price _ x)).mono (hq'.trans hq)
    · rw [e.series_off _ _ hn (not_exists.mp he)]
      exact .zero

open Set

variable [Press] [Chief] [HullTheory] [Tuning.Theory] [ArcTheory]

theorem warm (ht : t.Badge f) {G} (hb : t.user.Built 0 G) (i)
    (hi : b.Last i) :
    b.Warm e l i ((e.agent b l).board.cuts G (Iio i.seat.packet)) := by
  let a := e.agent b l
  let c := e.film b l
  have slow := hb.bonus i
  rw [hi, pre_eq hb.toInstalled] at slow
  have sea (n) (C) : a.board.read t.pre n C →
      c.Mood n (t.ground (a.ticket n) n) C := id
  constructor
  · intro n Y hn hy hfree j x θ ht' hx
    exact Tuning.Film.thermal_song ((slow.thermal hn).mpr ⟨hy,hfree⟩)
      ht.film.badge.disjoint (sea n) j x θ ht' hx
  intro n Y γ side z d hn hy hfree hq j
  refine Tuning.Film.thermal_arc (slow.frame hn)
    ((slow.thermal hn).mpr ⟨hy,hfree⟩) (sea n) (w := l.width e.y)
    (b := j) (fun _ hg => ht.fine.width_at hn hg j) ?_ ?_ ?_ ?_ hq
  · exact wider (Tuning.Theory.shift ht.ok.suit)
      ((e.y.width_mono _ (by decide)).trans ht.lease.angular)
  · let m := (a.ticket n).mass
    change l.u + e.y.η * (1 + 2 * (m:ℝ)) + e.y.η ≤ l.u + _
    have hm : m ≤ Design.c 51 * (2 * e.y.depth) := ht.basic.meter.mass _
    have hm' : (m:ℝ) ≤ (Design.c 51:ℝ) * (2 * e.y.depth) := by exact_mod_cast hm
    rw [add_assoc]
    exact add_le_add le_rfl (by eprice [e.y.pos,hm'])
  · exact le_rfl
  · refine le_trans ?_ ht.lease.angular
    change 4 * e.y.charge ≤ e.y.aim e.j 130000
    yearprice []

end Troupe.Badge

variable [Press] [Chief] [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory] [RawTheory]
  [ChartTheory] [Stave.Theory] [Crown.Theory] [Performance] [Pay] [HullTheory] [CupTheory]
  [Score.Theory] [Lucid.LucidTheory] [Tuning.Theory]

theorem obtain_permit (hf : f.Legal l) :
    ∃ t G, Troupe.Permit (l := l) t G f := by
  have ha := hf.licensed.approved
  obtain ⟨t, ht⟩ := Troupe.make hf ha.licensed ha.ok.hall
  obtain ⟨G, hb⟩ := ht.booking.build_of_approved ha (e.agent b l).allows_zero
  exact ⟨t, G, {
    badge := ht
    built := hb
    rated := hb.rated
    use := ht.use
    paid := ht.paid
    rays := fun hs => ht.rays hb.toInstalled (ht.use hs) hs
    settles := fun hs => (ht.stereo (ht.use hs)).final ht.quiet
    mask := fun hs _ hi => (ht.stereo (ht.use hs)).mask (ht.after hi)
    warm := ht.warm hb
  }⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
