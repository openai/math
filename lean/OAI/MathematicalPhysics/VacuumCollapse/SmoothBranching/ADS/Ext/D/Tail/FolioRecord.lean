module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Orbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.FolioCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Oracle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.KBrokerPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Trimming for sharp-width earnings

To use certain tight regularity of the effective vacuum density
we cap the number of times we are allowed to feed on transaction
program samples. But we must account also for what the
invoice, with no such restriction, will require!

* `Edition`: Solver criterion for an annual extension.
* `recipe`: Mark the metric corrections with an additional letter.
* `sharp`: Budget for the solve with a **trim**, so we can invoke the
  WKB solver without guard checks on these transaction samples (this
  effectively caps the order in certain program variables at one).
* `broad`: Second solve. Same formal series. This time allow the
  nonlocal reads by sacrificing the tighter checks; work through
  the full evaluation depth.
* `Account`: low checks for a candidate bed including clearance
  of its leading term. Under these checks we prove the **mixed**
  price criteria needed for the evaluation and billing of the broad
  solve. This lets us also prove that the cost of trimming is
  affordable (`trim_price`): we charge any trimmed coefficient two
  transaction marker uses, which in turn, by settlement, entail
  further costs in waves or markers.
* Additionally it will matter that on an exterior region the trim
  makes no difference at all. We prepare this comparison by repeating
  the estimates with blank programs (`erased`).

This gives the oracle for the annual sweep (`Edition.oracle`) modulo:

* Guest prices (via `Edition.account`)
* Rotation and erasure comparisons on the solutions (`Bearings`).

We include actual invoicing (`Billing`) here.

The contract is `Primer`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Wax.Era
open scoped Doors XPay

open Ultra ZoomCalc Silo Crown Counter

variable [Request] [Design] [Forecast] [Zoom] (e : Era)

variable [Block] [Relay.Press] [T.Disk.Engine] [E.Size]

/-- Signed transaction stamps remain distinct. The extra letter
records expenditure on the positive-degree soft metric correction.
-/
abbrev Paper := Option e.orbit.Letters
abbrev header : MI e.Paper := MI.basis none

def series (h : K → Cloth K) : Series e.Paper (K → Cloth K) :=
  Series.single 0 e.nom + Series.single e.header (h - e.nom)

/-- Solve with this year's actual offset-independent inks, or
(for a second proof of agreement) with them erased. -/
def recipe (h : K → Cloth K) (erase : Bool) : Orbit.Recipe e.orbit e.Paper where
  bed := e.series h
  ink := if erase then 0 else
    fun i l b t v x => e.coat v i.cell l b t (0, x)

def labels : Orbit.InkLabels e.orbit e.Paper where
  pen i c := some (.inl ⟨i, c⟩)
  guest j := some (.inr j)

theorem good_labels : e.labels.Good where
  pen _ _ _ h := (sigma_mk_injective (Sum.inl.inj (Option.some.inj h)) :)
  sep h := congrArg Sigma.fst (Sum.inl.inj (Option.some.inj h))
  guest _ _ h := Sum.inr.inj (Option.some.inj h)
  ne _ _ _ h := Sum.inl_ne_inr (Option.some.inj h)

def record : Pen.Ledger e.Paper e.orbit.plan.Leaf where
  size i := Pen.Print.size (i.menu e.orbit.m)
  stamp := e.labels.pen
  inj := e.good_labels.pen
  disjoint h g := h (e.good_labels.sep g)

/-- Transaction marker? -/
def mark : e.Paper → ℕ
  | some (.inl ⟨_, .mark ..⟩) => 1
  | _ => 0

/-- Transaction wave? -/
def wave : e.Paper → ℕ
  | some (.inl ⟨_, .wave ..⟩) => 1
  | _ => 0

theorem selects : e.record.Select e.mark e.wave where
  capture := by
    rintro (_ | (⟨i, c⟩ | _)) h
    · exact (h rfl).elim
    · cases c <;> first | exact (h rfl).elim | exact ⟨_, _, _, rfl⟩
    · exact (h rfl).elim
  marks _ _ := rfl
  waves _ _ _ := Nat.succ_pos 0

abbrev tally := MI.weight e.mark

def broad : Orbit.Dispatch e.orbit e.Paper where
  stamps := e.labels
  grades := {n | n.size ≤ e.y.year.depth}
  relax := true
  frugal _ := ∅
  U := e.J

def sharp : Orbit.Dispatch e.orbit e.Paper where
  stamps := e.labels
  grades := e.broad.grades ∩ {n | e.tally n ≤ 1}
  relax := false
  frugal _ := {n | e.tally n = 1}
  U := e.J

variable {e}
namespace Calibrated
variable (c : e.Calibrated)
include c

theorem broad_ready : e.broad.Ready where
  stamps := e.good_labels
  down := MI.down_size _
  depth _ hn := hn
  solo _ := rfl
  frugal hn := hn.elim
  wide := c.room_J
  zone := Set.Subset.rfl

theorem sharp_ready : e.sharp.Ready where
  stamps := e.good_labels
  down := {
    zero := ⟨c.broad_ready.down.zero, (MI.weight_zero e.mark).le.trans (Nat.zero_le _)⟩
    mem {m n} hn hm := by
      refine ⟨c.broad_ready.down.mem hn.1 hm, ?_⟩
      obtain ⟨k, rfl⟩ := exists_add_of_le hm
      exact le_self_add.trans ((MI.weight_add e.mark m k).ge.trans hn.2) }
  depth _ hn := hn.1
  solo _ := rfl
  frugal {i n m} hn hm h := by
    have l := h.2
    change MI.weight e.mark _ ≤ 1 at l
    change MI.weight e.mark _ = 1 at hn hm
    rw [MI.weight_add, hn, hm] at l
    contradiction
  wide := c.room_J
  zone := Set.Subset.rfl

end Calibrated

theorem tx_frugal (i) (l : (i.staff e.orbit.m).Lane) (t) (h : (i.staff e.orbit.m).solo l = false) :
    e.sharp.mark i l t ∈ e.sharp.frugal i := by
  change MI.weight e.mark (MI.basis _) = 1
  rw [MI.weight_basis]
  unfold Pen.Staff.solo at h
  generalize (i.staff e.orbit.m).batch l = b at h ⊢
  rcases b with ⟨_ | _, b⟩
  · rfl
  · contradiction

/-! ## Bidding

A wave on every transaction lane buys three quarters of a p₀.
A marker buys a negotiable amount (0 for solo).
Tax included. -/

variable (e)

def trimBid (tip : ℝ) (i : e.Paper) : ℝ :=
  (e.mark i : ℝ) * tip + e.wave i * (0.75 * e.p0) + e.orbit.meter.tax

theorem wt (tip : ℝ) (n) : e.orbit.meter.wt (e.trimBid tip) n =
    (e.tally n : ℝ) * tip + (↑(MI.weight e.wave n : ℕ) : ℝ) * (0.75 * e.p0) := by
  apply MI.weight_unique _
    (fun n => (↑(MI.weight e.mark n : ℕ) : ℝ) * tip + (↑(MI.weight e.wave n : ℕ) : ℝ) * (0.75 * e.p0))
    _ _ n
  · simp
  · intro m i
    simp only [MI.weight_add, MI.weight_basis, Nat.cast_add, Meter.net, trimBid]
    ring

theorem wt_header (tip : ℝ) : e.orbit.meter.wt (e.trimBid tip) e.header = 0 := by
  rw [wt, tally, header, MI.weight_basis, MI.weight_basis]
  change ((0:ℕ):ℝ) * _ + ((0:ℕ):ℝ) * _ = _
  simp

section
omit [Block] [Relay.Press] [T.Disk.Engine] [E.Size]

theorem coin_eq : e.p0 = e.y.f * e.y.page.v 234.5 := by
  simp only [p0, Year.p, Fin.val_zero, pow_zero, mul_one]

theorem coin_pos : 0 < e.p0 := by rw [coin_eq]; xpay e.y.pos []

end

abbrev gratuity := 14 * e.p0

variable {e} in
/-- At a settled degree we could trim away, the bid has a high wage. -/
theorem high_wt {n} (hn : 1 < e.tally n) (h : e.record.Settled n) :
    58 * e.p0 ≤ e.orbit.meter.wt (e.trimBid e.gratuity) n := by
  rw [wt, gratuity]
  let w : ℕ := MI.weight e.wave n
  have bound : 58 ≤ (e.tally n : ℝ) * 14 + (w : ℝ) * 0.75 := by
    rcases eq_or_lt_of_le (show 2 ≤ e.tally n from hn) with he | hk
    · have : (48:ℝ) ≤ w := by exact_mod_cast h.two e.selects he.symm
      rw [← he]; linarith only [this]
    · have h1 : (24:ℝ) ≤ w := by exact_mod_cast h.one e.selects (Nat.lt_of_succ_lt hn)
      have h2 : (3:ℝ) ≤ e.tally n := by exact_mod_cast (show 3 ≤ _ from hk)
      linarith only [h1, h2]
  rw [← mul_assoc _ 14, ← mul_assoc _ 0.75, ← add_mul]
  exact mul_le_mul_of_nonneg_right bound e.coin_pos.le

variable {e} in
theorem any_wt {n} (hn : 1 < e.tally n) (d : ℝ) :
    d ≤ e.orbit.meter.wt (e.trimBid (max d 0)) n := by
  rw [wt]
  have hd := le_max_right d 0
  apply le_trans (le_max_left d 0)
  apply le_add_of_le_of_nonneg
  · exact le_mul_of_one_le_left hd (by exact_mod_cast hn.le)
  · have := e.coin_pos.le
    positivity

/-! ## Recipes in stock -/

abbrev swatch (a : Year.Cell) : Orbit.Swatch :=
  fun l b t _ z => e.coat (z.1 2) a l b t (0, (Sky.turn z.1).pos z.2)

/-- Available program material. None on solo lanes of our pens.
We will insert transaction ink even without local guard freedom.
The negotiability in guard expense means we will need a second
invocation, accounting also for cheap-width corrections. -/
structure Garb (P : Ledger) : Prop where
  flat (v a) : a ∈ e.retained → ∀ l b t u x, e.coat v a l b t (u, x) = e.coat v a l b t (0, x)
  solo (v a) : a ∈ e.retained → ∀ l : e.staff.Lane, e.staff.solo l = true → e.coat v a l = 0
  wide (a) : a ∈ e.retained → ∀ l b t, UniformZ e.orbit.R (e.swatch a l b t ())
  price (a) : a ∈ e.retained → ∀ v l b t x, Price (15 * e.p0) (e.coat v a l b t (0, x))
  tape (a) : a ∈ e.retained → ∀ l b t, P (tick 1) (e.swatch a l b t)
  time {s t : K} : Round e.y.time.inherited e.y.time.slow s t → ∀ v a, a ∈ e.retained →
    Silo.Coat.Moves e.staff (e.coat v a) (e.coat (v+s) a) (AxK.shiftT t)

variable {h : K → Cloth K} {erase : Bool}

theorem recipe_head :
    (e.recipe h erase).bed 0 = e.nom := by
  simp only [recipe, series, Series.add_apply, Series.single_same,
    Series.single_ne (MI.basis_ne_zero _).symm, add_zero]

theorem recipe_header :
    (e.recipe h erase).bed e.header = h - e.nom := by
  simp only [recipe, series, Series.add_apply, Series.single_ne (MI.basis_ne_zero _),
    Series.single_same, zero_add]

theorem recipe_else {n} (hn : n ≠ 0) (hn' : n ≠ e.header) :
    (e.recipe h erase).bed n = 0 := by
  simp only [recipe, series, Series.add_apply, Series.single_ne hn, Series.single_ne hn', add_zero]

omit [Request] [Design] [Forecast] [Block] [Relay.Press] [T.Disk.Engine] [E.Size] in
abbrev desk (v : K) : Orbit.Cases := (0, Passport.calm v)

theorem desk_bed (v n) :
    ((e.recipe h erase).plays (desk v)).bed n =
    Orbit.silk ((e.recipe h erase).bed n v) :=
  Orbit.pose_calm ..

theorem desk_pen {P} (g : e.Garb P) (v i θ) :
    ((e.recipe h erase).plays (desk v)).pen i θ = if erase then 0 else e.coat v i.cell := by
  cases erase
  · rw [ite_eq_right (by decide)]
    funext l b t ⟨u, x⟩
    change e.coat v i.cell l b t (0, (Passport.wind (Passport.calm v)).pos x) = _
    rw [Passport.wind_calm, Rotate.Iso.pos_ident]
    exact (g.flat _ i.cell (e.orbit_mem i) ..).symm
  · rw [ite_eq_left rfl]
    rfl

variable [G.Office] [Geo.Widget] [Relay.Head]

structure Account (P : Ledger) (h : K → Cloth K) : Prop where
  garb : e.Garb P
  anchor : e.Anchor
  weather : e.orbit.Weather P
  wears : e.orbit.Wears P e.nom
  bedding : e.orbit.Bedding P 1 (h - e.nom)
  skin : e.Skin h
  dues (j) : Price e.z.year.netDues ((G.Office.single e.issue 0 0).seed j)

namespace Account

variable {e} {P : Ledger}
variable (a : e.Account P h)
include a

private theorem valid {d : Orbit.Dispatch e.orbit e.Paper} (hd : d.Ready)
    (mark : d.relax = false → ∀ i (l : (i.staff e.orbit.m).Lane) t,
      (i.staff e.orbit.m).solo l = false → d.mark i l t ∈ d.frugal i) :
    (e.recipe h erase).Valid d P where
  wears := e.recipe_head.symm ▸ a.wears
  more {n} hn hn0 := by
    by_cases he : n = e.header
    · rw [he, recipe_header, MI.size_basis]
      exact a.bedding
    rw [e.recipe_else hn0 he]
    exact .zero a.weather (hd.depth n hn)
  stamp i := by
    have hi := e.orbit_mem i
    cases erase
    · exact {
        wide := fun _ => a.garb.wide _ hi _
        price := fun _ _ _ _ => (a.garb.price _ hi ..).mono (mul_nonneg (by norm_num) e.coin_pos.le)
        tape := fun _ => a.garb.tape _ hi _
        guard := fun g l _ t hl h => (h (mark g i l t hl)).elim }
    · exact .blank a.weather d i

theorem broad_valid (erase) : (e.recipe h erase).Valid e.broad P :=
  a.valid a.anchor.broad_ready fun h => by cases h

theorem sharp_valid (erase) : (e.recipe h erase).Valid e.sharp P :=
  a.valid a.anchor.sharp_ready fun _ => tx_frugal

theorem symmetric (v n x) : (((e.recipe h erase).plays (desk v)).bed n x).IsSymm := by
  rw [desk_bed]
  apply Matrix.IsSymm.map
  by_cases hn : n = 0
  · rw [hn, recipe_head]
    exact a.anchor.gross.symm v x
  by_cases he : n = e.header
  · rw [he, recipe_header]
    exact (a.skin.gross.symm v x).sub (a.anchor.gross.symm v x)
  rw [e.recipe_else hn he]
  exact Matrix.isSymm_zero

end Account

/-! ## Pocket

A more expensive width is used to count through
the aperture and through the region used by the guest. -/

def precinct := {x | ∃ y ∈ (e.J ∪ e.issue.area), x ∈ disc e.rwth y}

section
omit [G.Office] [Geo.Widget] [Relay.Head] [E.Size]

theorem precinct_wide : Avg.Wide e.orbit.meter.fine e.precinct := by
  rintro x ⟨y, hy, hx⟩ z hz
  have h : z ∈ disc e.rwth x := disc_anti (show e.rwth ≤ _ by xpay e.y.pos []) hz
  refine ⟨y, hy, ?_⟩
  simpa only [mem_disc, sub_add_sub_cancel] using (mem_disc.mp h).add (mem_disc.mp hx)

namespace Calibrated
variable {e} (c : e.Calibrated)
include c

omit [Block] [Relay.Press] [T.Disk.Engine] in
theorem precinct_area {x} (hx : x ∈ e.issue.area) : |e.level x| ≤ 5 * e.W := by
  have hy := hx.2 1 (by norm_num)
  change |e.level x| ≤ _ * e.y.nextDial.W at hy
  norm_num at hy
  exact c.W_next.symm ▸ hy

omit [Block] [Relay.Press] [T.Disk.Engine] in
theorem precinct_win {x} (hx : x ∈ e.precinct) :
    x ∈ e.win (-0.5 * e.u) (2.9 * e.u) := by
  rcases hx with ⟨y, hy, h⟩
  have k := (c.move h).abs_lt c.W_exact.low
  rw [abs_of_pos c.W_pos] at k
  have lo : - e.level y ≤ 0.2 * e.u := by
    rcases hy with j | i
    · exact (neg_nonpos.mpr (by doors [c.lengths, c.J_win j])).trans (by doors [c.lengths])
    · exact (neg_le_abs _).trans ((c.precinct_area i).trans (by doors [c.lengths]))
  have hi : e.level y ≤ 2.6 * e.u := by
    rcases hy with j | i
    · doors [c.lengths, c.J_win j]
    · exact (le_abs_self _).trans ((c.precinct_area i).trans (by doors [c.lengths]))
  have b : e.W ≤ 0.3 * e.u := by doors [c.lengths]
  constructor
  · linarith only [(abs_lt.mp k).1, b, lo]
  · linarith only [(abs_lt.mp k).2, b, hi]

/-! ### Budget margins -/

theorem bid_cheap :
    e.y.x + e.orbit.meter.buffer ≤ e.bridge := by
  have h : e.y.page.Next e.z.page := c.orbit_costs.mile.1
  unfold bridge
  split <;> xpay e.y.pos [h, c.step.x]

omit [Block] [Relay.Press] [T.Disk.Engine] in
theorem bid_high :
    e.y.x + 2 * e.z.year.reserve ≤ e.y.f * e.y.page.v 227 := by
  have h : e.y.page.Next e.z.page := c.step.page ▸ c.zcut.page
  change _ + 2 * (e.z.x * e.z.page.v 215) ≤ _
  xpay e.y.pos [h, c.step.x]

theorem bid_tax :
    e.orbit.meter.tax ≤ e.y.f * e.y.page.v 227 :=
  (e.orbit.meter.tax_le.trans e.orbit.meter.spin_le).trans <|
    (le_add_of_nonneg_of_le e.y.pos.le
      (le_mul_of_one_le_left e.orbit.meter.reserve_pos.le (by norm_num : (1:ℝ) ≤ 2))).trans c.bid_high

theorem bid_dues :
    e.z.year.netDues ≤ e.p0 := by
  rw [coin_eq]
  have h : e.y.page.Next e.z.page := c.orbit_costs.mile.1
  change _ * (e.z.x * e.z.page.v 220) ≤ _
  xpay e.y.pos [h, c.step.x]

theorem mark_pay :
    e.gratuity + e.orbit.meter.tax ≤ 15 * e.p0 := by
  have : e.orbit.meter.tax ≤ e.p0 :=
    c.bid_tax.trans (by rw [coin_eq]; xpay e.y.pos [])
  unfold gratuity
  linarith only [this]

theorem wave_pay (j) :
    0.75 * e.p0 + e.orbit.meter.tax ≤ e.y.year.p j := by
  rw [coin_eq]
  refine (add_le_add le_rfl c.bid_tax).trans (le_trans ?_ (show e.p0 ≤ _ from ?_))
  · rw [coin_eq]; xpay e.y.pos []
  · rw [coin_eq]
    exact le_mul_of_one_le_right (by xpay e.y.pos []) (one_le_pow₀ (by norm_num))

end Calibrated

theorem fine_nonneg : 0 ≤ e.orbit.meter.fine := by xpay e.y.pos []

theorem fine_ge : e.orbit.S ≤ e.orbit.meter.fine := by
  dsimp only [orbit]
  split <;> xpay e.y.pos []

theorem tax_dues : e.orbit.meter.tax ≤ e.z.year.netDues := by
  change e.z.x * c 191.1 ≤ (9 / 10) * (e.z.x * e.z.page.v 220)
  xpay e.z.pos []

end

omit [G.Office] [Geo.Widget] [Relay.Head] in
theorem wave_bid (ca : e.Calibrated) (i : e.orbit.plan.Leaf) (tip : ℝ)
    (k) (hk : Pen.Coin.Wave k = true) :
    e.trimBid tip (e.labels.pen i k) ≤ (i.year e.orbit.m).batchFare i.cell k.batch := by
  cases k with
  | wave b j t =>
    change (↑(0:ℕ) : ℝ) * tip + (1:ℕ) * _ + _ ≤ (i.year e.orbit.m).p i.cell.rank
    rw [Plan.Leaf.year, e.orbit_stand i, Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul]
    exact ca.wave_pay _
  | solo b t =>
    change (↑(0:ℕ) : ℝ) * tip + (0:ℕ) * _ + _ ≤ _
    rw [Nat.cast_zero, zero_mul, zero_add, zero_mul, zero_add]
    exact (e.tax_dues.trans e.orbit.meter.net_le).trans
      (ca.orbit_costs.ok.mileage.fare (i.here _) _ _ _)
  | _ => contradiction

namespace Account

/-! ## Price checks for the broad invocation -/

variable {e} {P : Ledger} (a : e.Account P h)
variable {u : User (e.broad.agency P)} (visa : Orbit.Visa u)
include a

private theorem pen_price (v i θ l b t x) :
    Price (15 * e.p0) (((e.recipe h erase).plays (desk v)).pen i θ l b t x) := by
  cases erase
  · exact a.garb.price _ (e.orbit_mem i) ..
  · exact Price.zero

include visa

private theorem guest (v f j) :
    Price e.z.year.netDues (((u.guest f).single (desk v)).seed j) := by
  rw [visa.single]
  exact a.dues j

theorem deposit (v) : u.Deposit (e.recipe h erase).plays (desk v) where
  cap _ hn := hn
  symmetric _ x := a.symmetric v _ x
  pen i θ l b t x := (a.pen_price v i θ l b t x).mono
    (a.anchor.bid_dues.trans (le_mul_of_one_le_left e.coin_pos.le (by norm_num)))
  guest := a.guest visa v
  tone _ _ t := (e.orbit.noTone t).elim

theorem marked (v) {tip} (htip : erase = false → tip = e.gratuity) :
    u.Marked (e.recipe h erase).plays (desk v) (e.trimBid tip) where
  guest f j := (a.guest visa v f j).mono (by
    change (↑(0:ℕ) : ℝ) * _ + (0:ℕ) * _ + _ ≤ _
    rw [Nat.cast_zero, zero_mul, zero_add, zero_mul, zero_add]
    exact e.tax_dues)
  pen i θ := {
    wave := e.wave_bid a.anchor.toCalibrated i tip
    mark := by
      intro l b t x
      cases erase
      · refine (a.pen_price v i θ l b t x).mono ?_
        erw [htip rfl, Function.comp_apply]
        apply le_trans _ a.anchor.mark_pay
        generalize (_:Pen.Staff).batch l = k
        rcases k with ⟨_ | _, _⟩
        · change (↑(1:ℕ) : ℝ) * _ + (0:ℕ) * _ + _ ≤ _
          simp
        · change (↑(0:ℕ) : ℝ) * _ + (0:ℕ) * _ + _ ≤ _
          have : 0 ≤ e.gratuity := mul_nonneg (by norm_num) e.coin_pos.le
          simp [this]
      · exact Price.zero }

omit a in
theorem pocket (v) : u.Pocket (desk v) e.precinct where
  ahead := Finset.not_nonempty_empty
  tone := e.orbit.noTone
  view := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, .inl hz.1, mem_disc_self⟩
  wide := e.precinct_wide
  area f := by
    rw [visa.area]
    exact fun x h => ⟨x, .inr h, mem_disc_self⟩
  protects f := visa.protects f _
  root hn hf x _ := visa.shelter.porch.point e.fine_ge (desk v) hn hf x

omit visa

private theorem background (v x) :
    Logic.Background e.orbit.meter.fine ((e.recipe h erase).plays.lead (desk v) x) := by
  change Logic.Background _ (((e.recipe h erase).plays (desk v)).bed 0 x)
  rw [desk_bed, recipe_head]
  have b := Orbit.healthy_background (a.anchor.healthy v x)
  exact ⟨b.symmetric, b.price.mono (neg_le_neg e.fine_nonneg), b.negative,
    b.lower.mono e.fine_nonneg⟩

/-- All possible positive-grade payments for soft corrections. -/
private theorem money (v x) (cost : MI e.Paper → ℝ)
    (hcost : cost e.header ≤ e.bridge ∨
      x ∈ e.precinct ∧ cost e.header ≤ e.y.f * e.y.page.v 227)
    {n} (hn : n ≠ 0) :
    Price (cost n) (((e.recipe h erase).plays (desk v)).bed n x) := by
  rw [desk_bed]
  apply price_matrix_iff.mpr
  intro i j
  apply Price.ofK
  by_cases he : n = e.header
  · rw [he, recipe_header]
    rcases hcost with b | ⟨hx, b⟩
    · exact (a.skin.price v x i j).mono b
    · exact (a.skin.high v x (a.anchor.precinct_win hx) i j).mono b
  rw [e.recipe_else hn he]
  exact Price.zero

include visa

theorem paid (v) : u.Paid (e.recipe h erase).plays (desk v) :=
  .dual {
    deposit := a.deposit visa v
    pocket := pocket visa v
    lead := fun x _ => a.background v x
    bed := by
      intro n _ hn x hx
      apply a.money v x (fun k => e.y.x * k.size + 2 * e.z.year.reserve) _ hn
      rw [MI.size_basis, Nat.cast_one, mul_one]
      exact .inr ⟨hx, a.anchor.bid_high⟩
    cheap := by
      intro n _ hn x _
      apply a.money v x (fun k => e.y.x * k.size + e.orbit.meter.buffer) _ hn
      rw [MI.size_basis, Nat.cast_one, mul_one]
      exact .inl a.anchor.bid_cheap }

theorem weights (v) {tip} (htip : erase = false → tip = e.gratuity) :
    u.Weights (e.recipe h erase).plays (desk v) e.broad.grades (e.trimBid tip) e.precinct where
  down := visa.ready.down
  through := Set.Subset.rfl
  marked := a.marked visa v htip
  pocket := pocket visa v
  lead x _ := a.background v x
  bed := by
    intro n _ hn x hx
    apply a.money v x (fun k => e.orbit.meter.wt (e.trimBid tip) k + _) _ hn
    rw [wt_header, zero_add]
    exact .inr ⟨hx, a.anchor.bid_tax⟩
  cheap := by
    intro n _ hn x _
    apply a.money v x (fun k => e.orbit.meter.wt (e.trimBid tip) k + _) _ hn
    rw [wt_header, zero_add]
    exact .inl ((min_le_right ..).trans
      ((le_add_of_nonneg_left e.y.pos.le).trans a.anchor.bid_cheap))

end Account

/-! ## Effective output grades -/

variable [Pen.Press] [Pen.Chief]

abbrev jetE (h : K → Cloth K) (erase : Bool) := (e.recipe h erase).E e.labels
abbrev jetH (h : K → Cloth K) (erase : Bool) := (e.recipe h erase).H e.labels

namespace Account

variable {e} {P : Ledger} (a : e.Account P h)
variable {u : User (e.broad.agency P)} (visa : Orbit.Visa u)

omit [Pen.Press] [Pen.Chief] in
private theorem loose (P : Ledger) (v i n) :
    (e.recipe h erase).plays.Loose (e.broad.agency P) (desk v) i n where
  bed := by
    intro d _ hne
    by_cases hd : d = 0
    · rw [hd]; rfl
    by_cases hd' : d = e.header
    · rw [hd']
      exact funext fun _ => MI.basis_ne (show some _ ≠ none by simp)
    · exact False.elim <| hne <| by
        rw [desk_bed, e.recipe_else hd hd']
        funext x
        ext i j <;> simp [Orbit.silk]
  tone g := (e.orbit.noTone g).elim

variable [ArcTheory] [ElemTheory] [Pay]

include a visa

private theorem settles : u.Settles (e.recipe h erase).plays Set.univ :=
  Pay.final {
    licensed := visa.license
    booking := visa.booking
    playsUse := visa.use (a.broad_valid _)
    ports _ _ _ := rfl
    stage _ _ _ _ := rfl
    single _ _ _ _ := by rw [visa.single, visa.single]
    guest _ _ _ _ := funext fun _ => by rw [visa.pilot, visa.pilot]
    tone g := (e.orbit.noTone g).elim
    plays _ _ _ := rfl
    ether hf := Orbit.ether_fixed hf }
    (fun _ _ _ hf => visa.shelter.fixed hf)

variable [Crown.Theory] [Crown.Performance]

/-- We can count the wage in the positive-degree output provided the rate
covers whenever the pen stamp counts are settled. -/
private theorem count {n} (hn : n ∈ e.broad.grades) (h0 : n ≠ 0)
    {tip} (htip : erase = false → tip = e.gratuity)
    {r} (rate : e.record.Settled n → r ≤ e.orbit.meter.wt (e.trimBid tip) n)
    (v) :
    Price r (e.jetE h erase n v) ∧ ∀ z ∈ e.Ω, Price r (e.jetH h erase n v z) := by
  suffices
      Price r ((u.score (desk v)).e (u.ink 0 (e.recipe h erase).plays (desk v)) Set.univ n) ∧
      Raw.Above e.broad.Ω r
        ((u.score (desk v)).ham (u.ink 0 (e.recipe h erase).plays (desk v)) Set.univ n) by
    rw [visa.score, visa.ink] at this
    exact ⟨fun x => this.1 (0, x), fun z hz => this.2 (0, z) ⟨hz.2, hz.1⟩⟩
  by_cases pc : e.record.Settled n
  · obtain ⟨_, b⟩ := visa.booking.build visa.license (e.broad.agency P).allows_zero
    obtain ⟨_, e1, e2⟩ := b.rated.weights (visa.use (a.broad_valid _))
      (a.weights visa v htip) hn h0 isLowerSet_univ
    exact ⟨e1.mono (rate pc), e2.mono (rate pc)⟩
  have s := a.settles (erase := erase) visa
  constructor
  · have eq := not_ne_iff.mp fun hh => pc fun i => s.e hn (loose _ v i n) hh
    rw [eq]
    exact Price.zero
  · have eq := Classical.byContradiction fun hh => pc fun i => s.ham hn (loose _ v i n) hh
    intro z hz
    rw [eq hz]
    exact Price.zero

omit visa
variable [Orbit.Ticketing]

theorem trim_price {n} (hn : n ∈ e.broad.grades) (omit_n : n ∉ e.sharp.grades) (v) :
    Price (58 * e.p0) (e.jetE h false n v) ∧
      ∀ z ∈ e.Ω, Price (58 * e.p0) (e.jetH h false n v z) := by
  have h0 : n ≠ 0 := fun he => omit_n (he ▸ a.anchor.sharp_ready.down.zero)
  have tx : 1 < e.tally n := not_le.mp fun k => omit_n ⟨hn, k⟩
  obtain ⟨_, c⟩ := Orbit.Ticketing.issue a.weather a.anchor.broad_ready
  exact a.count c hn h0 (fun _ => rfl) (high_wt tx) v

theorem erased {n} (hn : n ∈ e.broad.grades) (omit_n : n ∉ e.sharp.grades) (v) :
    e.jetE h true n v = 0 ∧ ∀ z ∈ e.Ω, e.jetH h true n v z = 0 := by
  have h0 : n ≠ 0 := fun he => omit_n (he ▸ a.anchor.sharp_ready.down.zero)
  have tx : 1 < e.tally n := not_le.mp fun k => omit_n ⟨hn, k⟩
  obtain ⟨_, c⟩ := Orbit.Ticketing.issue a.weather a.anchor.broad_ready
  have p (r) := a.count (erase := true) c hn h0 (by simp) (fun _ => any_wt tx r) v
  exact ⟨zero_of_price (fun r => (p r).1), fun z hz => zero_of_price (fun r => (p r).2 z hz)⟩

end Account

/-! ## Trim and sharp regularity -/

def rounds : Finset (MI e.Paper) := MI.cap e.y.year.depth
def edits := e.rounds.filter fun n => e.tally n ≤ 1

variable (h)
def sumE (s : Finset (MI e.Paper)) := ∑ n ∈ s, e.jetE h false n
def sumH (s : Finset (MI e.Paper)) := ∑ n ∈ s, e.jetH h false n

/-- Actual issuance, at **full** bed. -/
def Billing : Prop :=
  ∀ v, Invoice.Answer (e.keepLedger v) e.focus (Call.tint (h v))
    (e.sumE h e.rounds v) (e.sumH h e.rounds v)

/-- Rotation, periodicity and availability of a comparison (exact on
the exterior region) with the same solver with programs blanked out. -/
structure Bearings (n : MI e.Paper) : Prop where
  spun : Orbit.Spun (e.recipe h false) e.broad n
  time_e (s t) : Round e.y.time.inherited e.y.time.slow s t → ∀ v x,
    e.jetE h false n (v+s) (AxK.shiftT t x) = e.jetE h false n v x
  time_h (s t) : Round e.y.time.inherited e.y.time.slow s t → ∀ v z, z ∈ e.Ω →
    e.jetH h false n (v+s) (AxK.shiftT t z.1, z.2) = e.jetH h false n v z
  erase_e (v x) : x ∈ e.V → e.jetE h false n v x = e.jetE h true n v x
  erase_h (v z) : z ∈ e.Ω → z.1 ∈ e.V → e.jetH h false n v z = e.jetH h true n v z

/-- Turning tape earnings into sharp densities. -/
def Thermal (P : Ledger) : Prop :=
  ∀ E H, e.orbit.Calm P e.J E H → e.Warm e.J (fun v x => (E v x).map KC.re)

/-- Check that unrotated material has the needed period. -/
def Faces : Prop :=
  ∀ a ∈ e.retained, Passport.FacingAz (e.y.year.pen a 20000) (e.y.leaflet.ratio a)
    e.y.time.slow e.mz e.y.time.inherited (e.b.stave .full a) (e.b.band .full a)

/-- Renewal data sufficient to buy a wake-extension trim solve.
No previous user credentials (not even occurrence as an actual year)
are assumed. -/
structure Edition (P : Ledger) : Prop where
  weather : e.orbit.Weather P
  temp : e.Thermal P
  entry : Orbit.Entry P e.nom
  skin {g} : e.Skin g → ∀ i j, P (tick 1) (fun _ z => Orbit.pose (g - e.nom) z.1 z.2 i j)
  garb : e.Garb P
  facing : e.Faces

def cream (v x) := (e.sumE h e.edits v x).map KC.re
def clouding (v z) := (e.sumH h e.edits v z).re

section
omit [Pen.Press] [Pen.Chief] [G.Office] [Geo.Widget] [Relay.Head]
variable {n : MI e.Paper}

theorem mem_rounds : n ∈ e.rounds ↔ n ∈ e.broad.grades :=
  MI.mem_cap

theorem mem_edits : n ∈ e.edits ↔ n ∈ e.sharp.grades :=
  Finset.mem_filter.trans (and_congr (e.mem_rounds) .rfl)

theorem edit_sub : e.edits ⊆ e.rounds := Finset.filter_subset _ _

open scoped Classical in
variable {e} in
private theorem omitted {n : MI e.Paper} (hn : n ∈ e.rounds \ e.edits) :
    n ∈ e.broad.grades ∧ n ∉ e.sharp.grades := by
  rwa [← mem_rounds, ← mem_edits, ← Finset.mem_sdiff]

omit [E.Size] in
theorem orbit_op : e.orbit.S ≤ e.opWidth := by
  dsimp only [orbit, opWidth]; split <;> xpay e.y.pos []

end

namespace Account
variable {e h} {P : Ledger}
variable [ArcTheory] [ElemTheory] [Crown.Theory] [Orbit.Ticketing]
variable (a : e.Account P h)
variable (b : ∀ n ∈ e.broad.grades, e.Bearings h n)
include a b

section

open scoped Classical

variable [Pay] [Crown.Performance]

theorem trim (bill : e.Billing h) (v) :
    e.Trim h (e.cream h) (e.clouding h) v (e.sumE h e.rounds v) (e.sumH h e.rounds v) where
  answer := bill v
  density x _ := by
    have hd : Price (58 * e.p0) (e.sumE h e.rounds v x - e.sumE h e.edits v x) := by
      simp only [sumE, Finset.sum_apply]
      rw [← Finset.sum_sdiff_eq_sub e.edit_sub]
      exact Price.sum fun n hn => (a.trim_price (omitted hn).1 (omitted hn).2 v).1 x
    apply Price.sub_symm
    apply price_matrix_iff.mpr fun i j => ?_
    simpa only [cream, Matrix.map_apply, Matrix.sub_apply, KC.sub_re] using (hd i j).re
  ham z hz := by
    apply Price.sub_symm
    rw [clouding, ← KC.sub_re]
    apply Price.re
    simp only [sumH, Finset.sum_apply]
    rw [← Finset.sum_sdiff_eq_sub e.edit_sub]
    exact Price.sum fun n hn => (a.trim_price (omitted hn).1 (omitted hn).2 v).2 z hz
  exact_f x _ hx := by
    apply congrArg (fun m : KM => m.map KC.re)
    simp only [sumE, Finset.sum_apply]
    apply Finset.sum_subset e.edit_sub
    intro n hn hg
    have mn := e.mem_rounds.mp hn
    rw [(b n mn).erase_e v x hx, (a.erased mn (e.mem_edits.not.mp hg) v).1]
    rfl
  exact_h z hz hx := by
    apply congrArg KC.re
    simp only [sumH, Finset.sum_apply]
    apply Finset.sum_subset e.edit_sub
    intro n hn hg
    have mn := e.mem_rounds.mp hn
    rw [(b n mn).erase_h v z hz hx, (a.erased mn (e.mem_edits.not.mp hg) v).2 z hz]

end

variable [Score.Theory] [Lucid.LucidTheory]

theorem calm :
    e.orbit.Calm P e.J (e.sumE h e.edits) (e.sumH h e.edits) := by
  apply Orbit.Calm.sum (a.weather.bank.stable le_rfl)
  intro n hn
  obtain ⟨_, c⟩ := Orbit.Ticketing.issue a.weather a.anchor.sharp_ready
  have k := e.mem_edits.mp hn
  obtain ⟨g, g'⟩ := (b n k.1).spun
  exact c.calm rfl (a.sharp_valid _) k ⟨g, g'⟩

theorem froth (t : e.Thermal P) : e.Froth (e.cream h) where
  warm := t _ _ (a.calm b)
  time v x _ s z r := by
    apply congrArg (fun m : KM => m.map KC.re)
    simp only [sumE, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n hn => (b n (e.mem_edits.mp hn).1).time_e s z r v x
  lifts := .matrix fun i j =>
    (((a.calm b).wide.lifts.entry i j).re).mono (Set.subset_univ _)
  symm v x _ := by
    apply Matrix.IsSymm.map
    simp only [sumE, Finset.sum_apply, Matrix.IsSymm, Matrix.transpose_sum]
    obtain ⟨_, c⟩ := Orbit.Ticketing.issue a.weather a.anchor.sharp_ready
    exact Finset.sum_congr rfl fun n hn =>
      c.skyE_symm (a.sharp_valid false) (e.mem_edits.mp hn) (Passport.calm v)
        (fun _ _ => a.symmetric v _) x

theorem mist : e.Mist (e.clouding h) where
  hol v z hz := by
    intro _ hg hs
    exact ((a.calm b).hol v z.1 z.2 hz.2 hz.1 hg (fun _ ht => disc_anti e.orbit_op (hs ht))).re
  lifts := ((a.calm b).lift.mono (fun _ hx => ⟨hx.2.2, hx.2.1⟩)).re
  time v z hz s t r := by
    apply congrArg KC.re
    simp only [sumH, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n hn => (b n (e.mem_edits.mp hn).1).time_h s t r v z hz
  axial v z hz t := by
    rw [← Rotate.Iso.azMat_eq_rotM, Rotate.Iso.azMat_mulVec_eq_rot]
    exact congrArg KC.re ((a.calm b).axial v _ _ hz.2 hz.1 t)

end Account

theorem Edition.oracle
    [Orbit.Ticketing] [ArcTheory] [ElemTheory] [Pay] [Crown.Theory] [Crown.Performance]
    [Score.Theory] [Lucid.LucidTheory]
    {e : Era} {P : Ledger} (q : e.Edition P)
    (book : ∀ g, e.Skin g → e.Account P g)
    (bill : ∀ g, e.Account P g → e.Billing g)
    (bearings : ∀ g, e.Account P g → ∀ n ∈ e.broad.grades, e.Bearings g n) : e.Oracle := by
  intro g hg
  have a := book g hg
  have b := bearings g a
  exact ⟨e.cream g, e.clouding g, a.froth b q.temp, a.mist b,
    fun v => ⟨_, _, a.trim b (bill g a) v⟩⟩

/-! ## Billing -/

omit [Pen.Press] [Pen.Chief] in
private theorem focus_eq (P : Ledger) (v) : (e.broad.agency P).world (desk v) = e.focus := by
  unfold Agency.world Meter.world focus Score.World.loc
  congr 1
  exact Set.ext fun z => and_comm

private abbrev sight : Invoice.Visit e.orbit.plan :=
  fun _ => e.issue.receipt 0 0

namespace Account

variable {e h} {P : Ledger} (a : e.Account P h)
variable {u : User (e.broad.agency P)} (visa : Orbit.Visa u)
include visa

omit [Pen.Press] [Pen.Chief] in
private theorem sighted (v) : e.sight.Fits u (desk v) where
  pilot f θ := by rw [visa.pilot]; rfl
  accepts f := by
    rw [visa.single]
    change (e.issue.receipt 0 0).Accepts _ ((G.Office.single e.issue 0 0).play)
    refine ⟨rfl, ?_⟩
    simp only [G.Issue.receipt, sub_self]
    exact Price.zero

include a

omit [Pen.Press] [Pen.Chief] in
private theorem invoice (v θ) :
    ((Invoice.Riders.quiet e.orbit.noTone e.sight).issue u (e.recipe h false).plays (desk v)).ledger θ =
      e.keepLedger v := by
  have empty (f) : Invoice.Ledger.cells e.orbit.plan.ahead f = [] := by
    simp [List.eq_nil_iff_forall_not_mem, Invoice.Ledger.mem_cells]
  unfold Invoice.Order.ledger Invoice.Ledger.collection Invoice.Ledger.visit
  rw [empty, dite_eq_left (by rfl), List.nil_append, List.singleton_append]
  apply congrArg (List.cons e.guest)
  apply Invoice.Ledger.cells_congr rfl
  intro i hi _
  simp only [Invoice.Riders.issue, Invoice.Riders.order, visa.tape, desk, Orbit.tapeStage,
    desk_pen _ a.garb]
  rfl

omit a visa in
private theorem bed_cost (v) :
    (u.ink 0 (e.recipe h false).plays (desk v)).base (e.broad.agency P).cap =
      Call.tint (h v) := by
  have b : ((e.recipe h false).plays (desk v)).bed =
      Series.single 0 (Orbit.silk (e.nom v)) +
      Series.single e.header (Orbit.silk ((h - e.nom) v)) := by
    apply Series.ext
    intro n
    rw [desk_bed, Series.add_apply]
    by_cases hn : n = 0
    · rw [hn, recipe_head, Series.single_same, Series.single_ne (MI.basis_ne_zero _).symm, add_zero]
    rw [Series.single_ne hn, zero_add]
    by_cases hn' : n = e.header
    · rw [hn', recipe_header, Series.single_same]
    rw [Series.single_ne hn', e.recipe_else hn hn']
    ext <;> simp [Orbit.silk]
  change (((e.recipe h false).plays (desk v)).bed).eval e.y.year.depth = _
  rw [b, Series.eval_add, Series.eval_single, Series.eval_single,
    MI.size_zero, MI.size_basis, ite_eq_left (Nat.zero_le _),
    ite_eq_left (show 1 ≤ _ from e.y.year.menu.pos (by decide +kernel))]
  ext <;> simp [Orbit.silk, Call.tint]

omit visa

theorem billing [Orbit.Ticketing] [ArcTheory] [ElemTheory] [Crown.Theory]
    [Invoice.Theory] [RawTheory] : e.Billing h := by
  intro v
  obtain ⟨w, c⟩ := Orbit.Ticketing.issue a.weather a.anchor.broad_ready
  obtain ⟨_, b⟩ := c.booking.build c.license (e.broad.agency P).allows_zero
  have s := ((sighted c v).riders e.orbit.noTone _).statement b
    (c.use (a.broad_valid false)) (a.paid c v) (fun _ _ _ _ => rfl)
  have ans := s.valid.answer s.audit e.orbit.noTone 0
  rw [a.invoice c, e.focus_eq, bed_cost, c.score, c.ink] at ans
  convert ans using 1 <;> funext x
  · simp only [sumE, Score.eff, freeze, Series.eval, Finset.sum_apply]
    rfl
  · simp only [sumH, Score.action, freeze, Series.eval, Finset.sum_apply]
    rfl

end Account

/-! ## Assembling accounts -/

namespace Edition

section
omit [Pen.Press] [Pen.Chief] [Geo.Widget] [G.Office] [E.Size] [Relay.Head]

private theorem wd_le : e.wd ≤ e.orbit.R := by
  dsimp only [wd, orbit]; split <;> xpay e.y.pos []

variable {e} in
private theorem nom_le (c : e.Calibrated) : e.nomwidth ≤ e.orbit.R := by
  dsimp only [nomwidth, orbit]
  split
  · unfold basefee
    xpay e.y.pos []
  · xpay c.ycut.old_pos [c.ycut.rate]

omit [Request] [Design] [Forecast] [Block] [Relay.Press] [T.Disk.Engine] in
private theorem base_sub (f g : K → Cloth K) :
    Passport.base (f - g) = Passport.base f - Passport.base g := by
  funext z x
  simp [Passport.base, Breeze.base, sub_mul, mul_sub]

end

variable [G.Maker] [Relay.Loom] [ElemTheory]
variable {e h} {P : Ledger} (q : e.Edition P) (b : e.Base)
include b

omit [Relay.Head] in
private theorem lining :
    Passport.Lining e.orbit.R (Passport.base e.nom) e.ann e.issue.area := by
  have c := b.anchor
  have k {x} (hx : x ∈ e.issue.area) : |e.level x| ≤ 10 * e.DL :=
    (c.precinct_area hx).trans (by doors [c.lengths])
  exact Passport.Lining.sky (e.wd_pos.le.trans (wd_le _))
    (c.gross.width.mono' (nom_le c.toCalibrated))
    (fun v x hx => (c.gross.fake v x (b.fake.trans hx)).trans (b.flat x hx))
    c.healthy c.regular (fun _ hx => c.tube (k hx))
    fun _ hx y hy v => c.quiet v y (by rw [show e.level _ = _ from hy]; exact k hx)

include q

private theorem wears : e.orbit.Wears P e.nom where
  toEntry := q.entry
  healthy := b.anchor.healthy
  wide := (lining b).uniform
  penFee s hs v x := by
    rw [e.orbit_now hs]
    change Price _ (_ - e.nom _ _)
    rw [sub_self]
    exact Price.zero
  guestFee z x hx := by
    rw [Orbit.pose, (lining b).quiet z hx]
    erw [sub_self]
    exact Price.zero

variable [RawTheory]

private theorem bedding (s : e.Skin h) : e.orbit.Bedding P 1 (h - e.nom) where
  tape := q.skin s
  wide := by
    have u := Breeze.base_width (s.gross.width.mono' (wd_le _))
      (fun v x hx => (s.gross.fake v x (b.fake.trans hx)).trans (b.flat x hx))
      (e.wd_pos.le.trans (wd_le _))
    unfold Orbit.pose
    rw [base_sub]
    exact .matrix fun i j => ((u.sub (lining b).uniform).entry i j).ofK
  bound z x := by
    rw [Orbit.pose, base_sub]
    exact price_matrix_iff.mpr fun i j => Price.ofK
      (((Passport.healthy_base s.healthy z x).price i j).sub
        (((lining b).healthy z x).price i j))

theorem account (s : e.Skin h)
    (dues : ∀ j, Price e.z.year.netDues ((G.Office.single e.issue 0 0).seed j)) :
    e.Account P h where
  garb := q.garb
  anchor := b.anchor
  weather := q.weather
  wears := q.wears b
  bedding := q.bedding b s
  skin := s
  dues := dues

end Edition

end Wax.Era
end

/-- Obtain a trim for annual extension. -/
class Primer [Request] [Design] [Forecast] [Block] [Geo.Widget]
    [Relay.Press] [Relay.Loom] [Relay.Head] [T.Disk.Engine]
    [Pen.Press] [Pen.Chief] [E.Size] [G.Maker] [G.Office] : Prop where
  earn [ZoomCalc.Zoom] {e : Wax.Era} {P} : e.Base → e.Edition P → e.Oracle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
