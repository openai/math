module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Buyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.KBrokerPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Marker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Budget for polar steering

At P (the polar layer) we are using one pen, one lane, of a muted
batch, to effect both moments. See ADS `rell` on the price of the
polar steering. With this placement, not only is its price
privileged, it's possible to isolate its leading effect as a single
degree of the WKB expansion. `Star.read` prices even *changes*
beyond that degree using two general tests on the coefficients.

* Yearly arithmetic supports flexibility in choosing the steering
  gain; concrete rates at the opening.
* Place a marker with exact normalization.
* The single-pair head. Two-tier wage for stamps of the expansion
  and a discount method to price differences.
* `Site`: price the response purchased with a coupon. After
  clock averaging, this yields a ruling density on the central
  rays to high accuracy.
* `Session`: replay of the actual effective equation via a check
  receipt. Read the pair grade; this is the whole leading effect,
  with bilinearity and matching the coupon response. Need to
  replace metric by nominal only in approximating this one grade.
* `Concert.perform`: analysis of insertion. A setup for which one
  can guarantee `Output` (accuracy also on insertion and on
  arbitrarily small changes).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open scoped XPay
open Ultra ZoomCalc Cal Polaris
open Silo Crown Counter Marshal

section
variable [Request] [Design] [Forecast]

/-- Unit price (per stamp) for both wave and marker at P. -/
abbrev coin (y : Year) := y.cheap 9

/-- Public lower bound for paying stamps. -/
abbrev chip (y : Year) := y.f * y.menu.v 230

variable (y : Year)

/-! ## Bills -/

theorem cash : 10000 * y.x ≤ chip y ∧ chip y ≤ coin y := by
  rw [coin, Year.cheap, Year.p, show (9 : Year.Rank).val = 9 from rfl]
  xpay y.pos []

theorem x_gap : 4 * y.x ≤ y.B0 := by
  xpay y.pos []

theorem chip_pos : 0 < chip y := by linarith only [cash y, y.pos]

theorem coin_pos : 0 < coin y :=
  (chip_pos y).trans_le (cash y).2

/-- At the preliminary solve we bill over a single year. -/
theorem tax_gap [Zoom] (r : Roster) :
    100 * (r.meter r.y).tax ≤ chip r.y := by
  change 100 * (r.y.x * c 191.1) ≤ _
  xpay r.y.pos []

theorem stamp_gap (a : Year.Cell) {n} (b : Bool × Fin n) :
    chip y ≤ y.batchFare a b := by
  apply le_trans _ (fare_ge ..)
  eprice [y.pos]

theorem coat_gap : Coat.fee y ≤ chip y := by
  xpay y.pos []

theorem bed_gap :
    chip y ≤ 1.71 * y.f * y.menu.K ∧ chip y ≤ y.crewRadius := by
  xpay y.pos []

/-- Enough to afford deleting all the P cells before writing. -/
theorem erase_gap {n} (a : Year.Cell) (hr : a.rank = 9)
    (b : Bool × Fin n) (hn : Pen.muted b = false) :
    5 * coin y ≤ 0.99 * y.batchFare a b := by
  rw [Year.batchFare, Year.fare, hr, hn]
  have hp := coin_pos y
  split
  · rw [ite_eq_right (by decide)]
    change _ ≤ _ * (_ * coin y)
    linarith only [hp]
  · change 0 < y.p 9 / _ at hp
    change 5 * (y.p 9 / _) ≤ _
    linarith only [hp]

/-- Price of the polar waiver is within reach. -/
theorem schedule :
    Station.stop y 8 + 100 * (Station.Dial.dawn y).gain ≤ 4 * coin y ∧
    5 * coin y ≤ y.farPay ∧ y.farPay ≤ y.crewCut := by
  simp only [coin, Year.cheap, Station.stop, Year.P, Year.p,
    Station.Dial.dawn, Station.Dial.gain,
    show (9 : Year.Rank).val = 9 from rfl, show (8 : Year.Rank).val = 8 from rfl]
  xpay y.pos []

theorem depth : 4 ≤ y.depth := by
  eprice []

end

section
variable [Zoom] {P : Pier} {a : ℝ}

theorem Width.mono (h : Width P a) {v} (ha : a ≤ v) : Width P v :=
  fun x _ hy => h x (High.mono hy ha)

/-- From ambient width to a width for the polar reservation. -/
theorem Resonant.uniform {g : Layer} {w h} {J} (j : Resonant P g w h J)
    (ha : Width P a) (hw : w ≤ P.T) : UniformZ a J where
  lifts := j.lifts
  hol x := (j.wide x).mono fun _ hy =>
    ⟨(ha x hy).1.mono hw, (ha x hy).2.mono hw⟩

variable [Request] [Design] [Forecast] {y : Year}

omit [Zoom] in
theorem pen_gap (y : Year) (j : Year.Cell) (i) : 4 * y.x ≤ y.pen j i :=
  (x_gap y).trans (y.width_bounds ..).1

theorem Width.pen (h : Width P y.x) (j : Year.Cell) (i) :
    Width P (y.pen j i / 1000) := by
  have e : 1000 * y.x ≤ y.B0 := by xpay y.pos []
  exact h.mono ((le_div_iff₀' (by norm_num)).mpr (e.trans (y.width_bounds ..).1))

theorem Width.booth (h : Width P y.x) : Width P y.B0 :=
  h.mono ((le_mul_of_one_le_left y.pos.le (by norm_num)).trans (x_gap y))

theorem Width.coat (h : Width P y.x) : Width P (Coat.width y) :=
  h.mono (by xpay y.pos [])

theorem Width.dawn (h : Width P y.x) : Width P (Station.Dial.dawn y).first :=
  h.mono (by dsimp [Station.Dial.dawn]; xpay y.pos [])

end

section
variable [Request] [Design] [Block]

/-! ## At the opening -/

def rates : Rates := ⟨s 274, s 330, s 350, s 360⟩

theorem rates_pos : 0 ≤ rates.gain ∧ rates.gain ≤ rates.extra :=
  by dsimp [rates]; eprice []

theorem opening_gap [Forecast] : 2 * rates.extra ≤ (s 420 : ℝ) ∧
    (s 420 : ℝ) ≤ Station.openingYear.x := by
  dsimp [rates, Station.openingYear, Stage.Lane.startWt]
  eprice []

theorem rates_gap (T₀ : ℝ) (h : s 274.1 ≤ T₀) (h' : T₀ ≤ s 320) :
    0 < rates.w ∧ rates.w ≤ T₀ ∧
    1e8 * rates.w ≤ T₀ ∧ 1e8 * T₀ ≤ rates.gain ∧
    1e8 * rates.gain ≤ rates.extra ∧ 1e8 * rates.extra ≤ rates.model := by
  dsimp [rates]; eprice [h, h']

theorem opening_width {P : Pier} [AxK.Theory]
    (hs : Low (s 410) P.s) (h : P.T ≤ s 320) : Width P (s 420) :=
  .of_budget hs (by eprice [h]) (by eprice [h])

end

/-! ## Normalization

With the common tile fuel, this pays exactly the intended Price
with leading multiplier one. -/

namespace Dose
variable [Zoom]

/-- Normalization given external positive factor `f`
(polarization constant times fuel). -/
def Calibrated (f α n u r : K) (coin : ℝ) : Prop :=
  f * ((α⁻¹)^4 * n^2 * (u*r)^2) = mon (4 * coin)

def rate (f α n u : K) (coin : ℝ) : K :=
  (mon coin)^2 / u * α^2 / n / f.sqrt

theorem solution {q α n u : K} {coin : ℝ}
    (hq : 0 < q) (qp : ExactPrice 0 q)
    (ha : α ≠ 0) (ap : Price 0 α) (np : Low 0 n) (up : Low coin u) :
    Price coin (rate q α n u coin) ∧ Calibrated q α n u (rate q α n u coin) coin := by
  constructor
  · exact (((((Price.mon coin).pow 2).div up).mul (ap.pow 2) |>.div np).div
      (qp.sqrt hq.le).low).mono (by norm_num; linarith)
  · unfold Calibrated rate
    rw [← mul_div_assoc, div_pow, K.sq_sqrt hq.le]
    rw [show 4 * coin = (coin + coin) + (coin + coin) from by ring, mon_add, mon_add]
    field_simp [hq.ne', ha, np.ne_zero, up.ne_zero]

theorem nonzero {q α n u r : K} {coin : ℝ} (h : Calibrated q α n u r coin) : r ≠ 0 := by
  rintro rfl
  simp [Calibrated] at h
  exact (mon_pos _).ne h

end Dose

section
variable [Request] [Design] [Forecast]
open Pen.Print

/-- We use just one lane of the muted batch. -/
def tail (y : Year) : Fin (size y.menu) :=
  ⟨_ - 1, Nat.sub_lt (by eprice []) (by decide)⟩

def row (y : Year) : (staff y.menu).Lane :=
  lane y.menu (tail y) (.solo 0)

def batch (y : Year) : Bool × Fin (size y.menu) := (true, tail y)

theorem muted (y : Year) : Pen.muted (batch y) = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, beq_iff_eq.mpr (Nat.sub_add_cancel (by eprice []))⟩

theorem batch_row (y : Year) : (staff y.menu).batch (row y) = batch y :=
  batch_lane ..

theorem solo_row (y : Year) : (staff y.menu).solo (row y) = true :=
  solo_lane ..

theorem batch_fee (y : Year) (j : Year.Cell) (hj : j.rank = 9) :
    y.batchFare j (batch y) = coin y := by
  rw [Year.batchFare, Year.fare, hj, muted, ite_eq_left (by rfl), ite_eq_left (Or.inl rfl)]

variable [Zoom]

structure Marker.Suited (m : Marker) (y : Year) : Prop where
  rank : m.cell.rank = 9
  row_eq : m.lane = (row y).val
  fee : Price (coin y) m.rate

theorem Marker.Suited.valid {m : Marker} {P : Pier} {d : Docket}
    (s : m.Suited d.y) (h : Width P d.y.x) :
    m.Valid P d where
  solo _ e := Fin.ext (e.trans s.row_eq) ▸ solo_row d.y
  width := h.booth
  price := s.fee.mono (cash d.y).2

variable [Pen.Press]

theorem pol_row (l : Leaflet K) (y : Year) (j : Year.Cell) :
    ((l.mill y.menu j).paint (row y)).pol 0 = 0 := by
  rw [Leaflet.mill, row, paint_lane]
  rfl

abbrev Marker.Calibrated (m : Marker) (y : Year) (l : Leaflet K) (q : K) : Prop :=
  Dose.Calibrated q (l.mill y.menu m.cell).α (l.mill y.menu m.cell).n
    (l.amp m.cell (batch y)) m.rate (coin y)

def Marker.forCell (y : Year) (l : Leaflet K) (j : Year.Cell) (q : K) : Marker where
  cell := j
  lane := row y
  rate := Dose.rate q (l.mill y.menu j).α (l.mill y.menu j).n
    (l.amp j (batch y)) (coin y)

theorem Marker.build {y : Year} {l : Leaflet K} {j : Year.Cell} {q : K}
    (hj : j.rank = 9) (hl : l.Good y) (hq : 0 < q) (qp : ExactPrice 0 q) :
    (forCell y l j q).Suited y ∧ (forCell y l j q).Calibrated y l q := by
  have low : Low (coin y) (l.amp j (batch y)) := by
    rw [← batch_fee _ _ hj]
    exact (hl.amplitude ..).low
  obtain ⟨a, b⟩ := Dose.solution hq qp (hl.knob_pos _ 400000).ne'
    ((hl.knob j _).price.mono (y.width_pos ..).le)
    ((hl.knob j 200000).inv.low.mono (neg_nonpos.mpr (y.width_pos ..).le)) low
  exact ⟨⟨hj, rfl, a⟩, b⟩

end

/-! ## The pair grade -/

variable [Request] [Design] [Forecast]

/-- Alphabet for a year with a distinguished pen. -/
structure Star (y : Year) (σ : Type) where
  stamp : Pen.Coin (Pen.Print.size y.menu) → σ
  inj : Function.Injective stamp

namespace Star

variable {y : Year} {σ : Type} (s : Star y σ)

def head : MI σ := Pen.singleHead s.stamp (batch y) false

theorem head_def : s.head = Pen.muteHead s.stamp (tail y) := by
  unfold head batch
  rw [Pen.singleHead]
  exact ite_eq_left (muted y)

theorem here (c) : s.head (s.stamp c) = if c.batch = batch y then 1 else 0 := by
  rw [head_def]
  exact Pen.muteHead_stamp s.inj ..

theorem off (k) (h : k ∉ Set.range s.stamp) : s.head k = 0 :=
  Pen.singleHead_off _ _ _ h

theorem head_ne : s.head ≠ 0 := Pen.singleHead_ne_zero s.inj _ _

theorem head_size [Finite σ] : s.head.size = 4 := by
  rw [head_def, Pen.size_muteHead]

set_option backward.isDefEq.respectTransparency.types false in
/-- Any settled grade overlapping the pair must contain it. -/
theorem pair {n : MI σ} (h : Pen.Settled (n ∘ s.stamp))
    (k) (hn : n k ≠ 0) (he : s.head k ≠ 0) : s.head ≤ n := by
  obtain ⟨c, rfl⟩ : k ∈ Set.range s.stamp :=
    by_contra fun ho => he (s.off _ ho)
  rw [here] at he
  have e : c.batch = (true, tail y) := by simpa [batch] using he
  rw [head_def]
  cases c <;> cases e
  · exact h.muteHead_le s.inj (muted y) hn
  · rename_i neg
    have eq := (h.solo (tail y)).muted (muted y) neg
    exact h.muteHead_le s.inj (muted y) (neg := neg) (fun e => hn (eq.trans e))

/-! ## Letters of credit

All stamps have a comfortable minimum wage, except that we allow
a voluntary discount on the four letters of the pair. With zero
discount, even ignoring the marked-leaf mechanism, these letters
already bought nearly full price.
-/

def wage (r : ℝ) (k : σ) := if s.head k = 0 then chip y else coin y - r

theorem wage_cap {r} (hr : 0 ≤ r) (k : σ) : s.wage r k ≤ coin y := by
  rw [wage]
  split
  · exact (cash y).2
  · exact sub_le_self _ hr

theorem wage_head (r c) (h : c.batch = batch y) : s.wage r (s.stamp c) = coin y - r := by
  simp [wage, here, h]

variable [Finite σ]

def payout (tax r : ℝ) (n : MI σ) : ℝ :=
  MI.weight (fun k => s.wage r k - tax) n

theorem head_pay (tax : ℝ) :
    s.payout tax 0 s.head = 4 * (coin y - tax) := by
  rw [payout, head_def, Pen.weight_muteHead]
  rw [s.wage_head _ _ rfl, s.wage_head _ _ rfl, s.wage_head _ _ rfl, s.wage_head _ _ rfl]
  ring

variable {tax earn : ℝ} (ht : 100 * tax ≤ chip y) (he : earn ≤ y.x)
include ht he

theorem bed :
    chip y / 2 + tax ≤ chip y ∧
    4 * coin y + earn ≤ chip y / 2 + s.payout tax 0 s.head := by
  rw [head_pay]
  constructor <;> karith [ht, he, cash y, chip_pos y]

omit he in
private theorem floor {n : MI σ} (hn : n ≠ 0) (r : ℝ)
    (hr : ∀ k, n k ≠ 0 → chip y ≤ s.wage r k) :
    chip y - tax ≤ s.payout tax r n := by
  calc
    _ ≤ MI.weight (fun _ => chip y - tax) n := by
      rw [MI.weight_const, nsmul_eq_mul]
      exact le_mul_of_one_le_left (by karith [ht, chip_pos y])
        (by exact_mod_cast MI.size_pos.mpr hn)
    _ ≤ s.payout tax r n := Finset.sum_le_sum fun k _ => by
      by_cases h : n k = 0
      · rw [h, zero_smul, zero_smul]
      · exact nsmul_le_nsmul_right (sub_le_sub_right (hr k h) tax) _

/-- Any other settled grade affords the *incremental* price with gain.

In the disjoint case note we can use a large discount, making those
particular wages negative. That doesn't reduce the weight of `n`
at all; but for pricing differences by the meter estimate it gives
the full benefit of the discount, since the ink changes only on the
very batch being discounted.
-/
theorem finance {n : MI σ} (hn : n ≠ 0) (hd : n ≠ s.head)
    (h : Pen.Settled (n ∘ s.stamp)) :
    ∃ r ≥ 0, 4 * coin y + earn ≤ r + s.payout tax r n := by
  by_cases e : s.head ≤ n
  · refine ⟨0, le_rfl, ?_⟩
    obtain ⟨j, rfl⟩ := exists_add_of_le e
    rw [payout, MI.weight_add, ← payout, ← payout, head_pay]
    have hj : j ≠ 0 := fun he => hd (by rw [he, add_zero])
    have pj := s.floor ht hj 0 fun _ _ => by
      rw [wage, sub_zero]
      split
      · exact le_rfl
      · exact (cash y).2
    karith [pj, ht, he, y.pos, cash y]
  · refine ⟨_, mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (coin_pos y).le, ?_⟩
    have pj := s.floor ht hn (4 * coin y) fun k hk => by
      rw [wage, ite_eq_left (by_contra fun ne => e (s.pair h k hk ne))]
    karith [pj, ht, he, y.pos, cash y]

end Star

variable [Zoom]

abbrev light (d : Docket) := (d.meter d.y).m

/-- Put the star at the marker's active cell. In this economy, all
cells billed on the same year. -/
structure Sponsor (d : Docket) (m : Marker) {σ : Type}
    (s : Stamps d.plan (d.plan.menus (light d)) σ) : Prop where
  suited : m.Suited d.y
  active : m.cell ∈ d.cells .now
  good : s.Good

namespace Sponsor
variable {d : Docket} {m : Marker} {σ : Type}
  {s : Stamps d.plan (d.plan.menus (light d)) σ} (p : Sponsor d m s)

abbrev leaf : d.plan.Leaf := Cells.leaf p.active

abbrev star : Star d.y σ := ⟨s.pen p.leaf, p.good.pen _⟩

theorem pay {r} (hr : 0 ≤ r) (i : d.plan.Leaf) (c) :
    p.star.wage r (s.pen i c) ≤ (i.year (light d)).batchFare i.cell c.batch := by
  by_cases h : p.star.head (s.pen i c) = 0
  · rw [Star.wage, ite_eq_left h]
    have y : chip d.y = chip (i.year (light d)) := by cases i with
      | mk loc _ _ => cases loc <;> rfl
    rw [y]
    exact stamp_gap ..
  · obtain ⟨_, e⟩ : s.pen i c ∈ Set.range p.star.stamp :=
      by_contra fun ne => h (p.star.off _ ne)
    obtain rfl := p.good.sep e
    have hn : c.batch = batch d.y := by
      contrapose! h; change p.star.head (p.star.stamp c) = 0; rw [Star.here, ite_eq_right h]
    rw [hn]
    exact (p.star.wage_cap hr _).trans (batch_fee _ _ p.suited.rank).ge

theorem ink {P : Pier} {V : Vega P} {c : Bool → Voice}
    (hc : ∀ n, Soft V (c n)) {r} (hr : 0 ≤ r) (i : d.plan.Leaf)
    (l : (i.staff (light d)).Lane) (t b n z) :
    Price (p.star.wage r (s.pen i (.marker ((i.staff (light d)).batch l) n)))
      (m.pen c t i.stand i.cell l b n z) :=
  (m.price p.suited.fee hc ..).mono (p.star.wage_cap hr _)

theorem ink_change {a b} {x} (h : Price x (b - a)) (r : ℝ) (i : d.plan.Leaf)
    (l : (i.staff (light d)).Lane) (t e n z) :
    Price (p.star.wage r (s.pen i (.marker ((i.staff (light d)).batch l) n)) + (r + x))
      (m.mark b t i.stand i.cell l e n z - m.mark a t i.stand i.cell l e n z) := by
  by_cases hn : i.stand = .now ∧ i.cell = m.cell ∧ l.val = m.lane
  · obtain rfl : i = p.leaf := by rcases i; rcases hn with ⟨rfl, rfl, _⟩; rfl
    obtain rfl : l = row d.y := Fin.ext (hn.2.2.trans p.suited.row_eq)
    change Price (p.star.wage r (p.star.stamp (.marker
      ((Pen.Print.staff _).batch _) _)) + _) _
    rw [batch_row, Star.wage_head _ _ _ rfl, ← add_assoc, sub_add_cancel]
    exact m.price_sub p.suited.fee h ..
  · rw [Marker.mark, Marker.mark, m.mute _ _ hn, m.mute _ _ hn, sub_self]
    exact Price.zero

end Sponsor

omit [Zoom] in
/-- Read an arbitrarily small change off the single leading coefficient. -/
theorem Star.read {σ A : Type} [Finite σ] [Prices A] [AddCommGroup A] [PriceGroup A]
    {y : Year} (s : Star y σ) {tax earn p}
    (ht : 100 * tax ≤ chip y) (he : earn ≤ y.x) (u v : Series σ A)
    (zero : v 0 = u 0)
    (settled : ∀ {n : MI σ}, n.size ≤ y.depth → v n ≠ u n → Pen.Settled (n ∘ s.stamp))
    (lip : ∀ {n : MI σ}, n.size ≤ y.depth → n ≠ 0 → ∀ {r}, 0 ≤ r →
      Price (r + p + s.payout tax r n) (v n - u n)) :
    Price (4 * coin y + earn + p)
      ((v.eval y.depth - u.eval y.depth) - (v s.head - u s.head)) := by
  classical
  rw [Series.eval, Series.eval, ← Finset.sum_sub_distrib,
    ← Finset.sum_erase_eq_sub
      (MI.mem_cap.mpr (s.head_size.le.trans (depth y)))]
  refine Price.sum fun n h => ?_
  obtain ⟨hd, hn⟩ := Finset.mem_erase.mp h
  by_cases e : v n = u n
  · rw [e, sub_self]; exact Price.zero
  have h0 : n ≠ 0 := by rintro rfl; exact e zero
  obtain ⟨_, hr, pr⟩ := s.finance ht he h0 hd (settled (MI.mem_cap.mp hn) e)
  exact (lip (MI.mem_cap.mp hn) h0 hr).mono (by karith [pr])

/-! ## Spending on a pair

The coupon formula (`Dict`) on these pure waves, combined with
`Page.mean`, gives a mixed `chord`. Marker normalization buys
exactly the desired scale, in spite of the port factor and pen
knobs. -/

section
open Dict.Mint

/-- Site of expenditure. -/
structure Site (y : Year) where
  cell : Year.Cell
  leaf : Leaflet K
  snap : Pen.Snap (Pen.Print.staff y.menu) K
  Λ : KC

namespace Site

variable {y : Year} (s : Site y)

abbrev κ (y : Year) := Power.κ (Pen.Print.staff y.menu)

abbrev fuel := Tile.fuel s.snap.stave.port

variable [Pen.Press]

/-- Marker with automatic normalization. -/
def marker : Marker := .forCell y s.leaf s.cell (κ y * s.fuel)

/-- Particular coupon request at tile clock `t`. -/
def slip (c : Bool → Voice) (t : K) : WZ.Slip (Pen.Print.staff y.menu) where
  k := y.key s.cell
  snap := s.snap
  Λ := s.Λ
  venue := s.snap.nominal
  solo := true
  batch := tail y
  neg := false
  drum := s.leaf.drum y.menu s.cell
  ink := s.marker.pen c t .now s.cell
  ct := t

/-- Measuring ray power for this request; one wing. -/
def power (c : Bool → Voice) (e : Bool) : Power (Pen.Print.staff y.menu) where
  i := row y
  e := e
  rate _ := s.marker.rate
  w n x := c n e x

abbrev cost : K :=
  (s.snap.mill.α⁻¹)^4 * s.snap.mill.n^2 * (s.leaf.amp s.cell (batch y) * s.marker.rate)^2

/-- Scale on the mixed chord before clock averaging. -/
def scale : K := -κ y * s.cost

theorem cost_power (c e t) : (s.power c e).cost (s.slip c t) = s.cost := by
  simp only [Power.cost, power, slip, Leaflet.drum_lane, batch_row, Fintype.prod_bool]
  simp only [cost, inv_pow, KC.ofK_mul, KC.ofK_pow, KC.ofK_inv, sq]
  rfl

abbrev faceValue (c : Bool → Voice) (e : Bool) (z : K) (a : DSL.Coord K) (i j) :=
  (s.snap.stave.glow e z a.1)^2 *
    Tile.leafRay (s.snap.wing e) (c false e) (c true e) z a i j

theorem target (c e) (q : Pen.Spot) (i j) : (s.power c e).target s.snap q i j =
    ((-κ y * s.faceValue c e q.z q.a i j : K) : KC) := by
  simp only [Power.target, power, Fintype.prod_bool, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, ← KC.ofK_mul]
  congr 1
  unfold faceValue Tile.leafRay Tile.ray κ Pen.Spot.l
  rw [div_eq_mul_inv, Matrix.col_apply, Matrix.col_apply]
  ring

variable {P : Pier} [Pen.Chief]

/-- Ready to buy. -/
structure Ready (V : Vega P) : Prop where
  page : ∃ r, Page V s.snap.stave r ∧ r.offset = 0 ∧ y.x ≤ r.pitch / 4
  grade : s.cell.rank = 9
  leaf : s.leaf.Good y
  mill : s.snap.mill = s.leaf.mill y.menu s.cell
  price : Price 0 s.Λ

/-- Mixed response at a point, before tile average. -/
structure Delivery (c : Bool → Voice) (x : K4) (F : K → KM) : Prop where
  lifts : Lifts F
  receipt (t) : ∃ f : WZ.Coupon (s.slip c t), f.Good ∧ F t = f.vac x

variable {s} {V : Vega P} {c : Bool → Voice} {x : K4} {F : K → KM}

theorem Delivery.visit (h : s.Delivery c x F) {t} (ht : F t ≠ 0) :
    ∃ e z a, Tile.Visit s.snap.stave x t e z a := by
  obtain ⟨_, hf, e⟩ := h.receipt t
  rw [e] at ht
  obtain ⟨b, q, face, hit, clk, -⟩ := hf.vac_covered ht (fun _ _ _ => True)
    ⟨⟨0, by intros; trivial⟩, by intros; trivial⟩ (by unfold WZ.Slip.coats; intros; trivial)
  exact ⟨b, q.z, q.a, hit, clk, face⟩

namespace Ready

variable (r : s.Ready V)
variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [Dict.Theory]
include r

omit [Pen.Chief] [Dict.Theory] in
theorem fuel_price : 0 < s.fuel ∧ ExactPrice 0 s.fuel := by
  obtain ⟨g, hp, offset, -⟩ := r.page
  obtain ⟨_, rich⟩ := hp.rich
  rw [fuel, rich.port]
  exact Tile.fuel_good rich.valid.port_pos (rich.valid.port_le.trans (by norm_num))
    (offset ▸ rich.valid.port_low)

theorem prepared : s.marker.Suited y ∧ s.marker.Calibrated y s.leaf (κ y * s.fuel) := by
  obtain ⟨hk, lk⟩ := Dict.Theory.κ (Pen.Print.staff y.menu)
  exact Marker.build r.grade r.leaf (mul_pos hk r.fuel_price.1)
    (by simpa using lk.mul r.fuel_price.2)

theorem scale_eq : s.scale * s.fuel = -mon (4 * coin y) := by
  rw [scale, mul_right_comm, neg_mul, neg_mul, cost, r.mill]
  exact congrArg Neg.neg r.prepared.2

theorem ne : s.scale ≠ 0 := by
  refine left_ne_zero_of_mul (show s.scale * s.fuel ≠ 0 from ?_)
  rw [r.scale_eq]
  exact neg_ne_zero.mpr (mon_pos _).ne'

theorem scale_price : Price (4 * coin y) s.scale := by
  rw [← mul_div_cancel_right₀ s.scale r.fuel_price.1.ne', r.scale_eq]
  simpa using (Price.mon (4 * coin y)).neg.div r.fuel_price.2.low

variable (hc : ∀ n, Soft V (c n))
include hc

theorem setup (e t) : (s.power c e).SetUp (s.slip c t) where
  constant := r.price
  nominal := rfl
  solo := rfl
  neg := rfl
  muted := muted y
  in_batch := batch_row y
  pol := by
    change (s.snap.mill.paint _).pol _ = _
    rw [r.mill]
    exact pol_row ..
  drum b := (r.leaf.drum y.menu s.cell (row y) e 0 b).low.ne_zero
  rate _ := (KC.ofK_eq_zero _).not.mpr (Dose.nonzero r.prepared.2)
  lifts n := ((hc n).lifts e).ofK
  price n x := (((hc n).price.apply e).apply x).ofK.mono (neg_nonpos.mpr (y.width_pos ..).le)
  stamp _ _ _ := s.marker.written c t ..
  blank i _ hn :=
    congrFun (congrFun (s.marker.mute c t fun h => hn (Fin.ext h.2.2)) e) false

variable (d : s.Delivery c x F) (hx : s.snap.Clean x)
include d hx

theorem estimate {t e z a} (h : Tile.Visit s.snap.stave x t e z a) (i j) :
    Price y.x (s.scale⁻¹ * (F t i j).re - s.faceValue c e z a i j) := by
  obtain ⟨f, hf, hf'⟩ := d.receipt t
  have canvas : 0.4 ≤ (s.snap.wing e).canvas a :=
    le_trans (by norm_num) (hx e z a h.hit h.face)
  have p := Dict.Theory.power hf (r.setup hc e t) (q := (z, a, 0)) h.face canvas h.slot
  change Price (y.pen s.cell 9000) (_ • f.vac ((s.snap.stave.wing e).hit z a) -
    (s.power c e).target s.snap _) at p
  rw [h.hit, ← hf', cost_power] at p
  have q := (p.entry i j).re
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, target,
    ← KC.ofK_inv, KC.sub_re, KC.mul_re, KC.ofK_re, KC.ofK_re, KC.ofK_im,
    zero_mul, sub_zero] at q
  have low : Low 0 (-κ y) := (Dict.Theory.κ _).2.low.neg
  have b := low.inv.mul q
  rw [neg_zero, zero_add, mul_sub, inv_mul_cancel_left₀ low.ne_zero] at b
  rw [scale, mul_inv, mul_assoc]
  exact b.mono (by karith [pen_gap y s.cell 9000, y.pos])

/-- Delivery after the last clock average. -/
theorem bill [ArcTheory] [TransferTheory] [FilterTheory] :
    Price (4 * coin y + y.x)
      ((integralZ unitZ F).map KC.re - (-mon (4 * coin y)) • chord V (c false) (c true) x) := by
  obtain ⟨_, hp, offset, toll⟩ := r.page
  intro i j
  change Price _ ((integralZ unitZ F i j).re - _ * chord V (c false) (c true) x i j)
  have lift : Lifts (fun t => s.scale⁻¹ * (F t i j).re) :=
    (LiftsOn.const _).mul (d.lifts.entry i j).re
  have mean := hp.mean (hc false) (hc true) offset toll lift
    (fun h => d.visit (fun e => h (by simp [e]))) (fun h => r.estimate hc d hx h i j)
  have linear : (integralZ unitZ F i j).re = integralZ unitZ (fun t => (F t i j).re) :=
    map_integralZ _ _ (KC.reₗ.comp (Matrix.entryLinearMap K KC i j))
  rw [integralZ_const_mul] at mean
  have p := r.scale_price.mul mean
  rw [mul_sub, mul_inv_cancel_left₀ r.ne, ← linear, ← mul_assoc] at p
  rw [← r.scale_eq]
  exact p

end Ready
end Site
end

/-! ## Reading the pair in a session

We'll obtain a session via a check receipt. All staffing is this
year, the marked cell is active, its ink priced as in
`Marker.Suited`. We then wield both performance (delta estimates) and
settlement (finding holes). The head component of the effective
equation suffices on two counts.

* On changing voices, only its change matters up to price, no
  matter how small a change. (`read`)
* We can also approximate that component on its own by using an
  alternative bed (the nominal metric). (`change_bed`)
-/

section
variable {α : Type} {ι : α → Type}
omit [Request] [Design] [Forecast]

/-- Projection for the effective equation. -/
def project : GM ι →ₗ[K] Layer where
  toFun g x := (g (0, x)).map KC.re
  map_add' _ _ := by ext; exact KC.add_re _ _
  map_smul' _ _ := by ext; exact KC.smul_re _ _

theorem project_price {p} {g : GM ι} (h : Price p g) : Price p (project g) :=
  fun x i j => ((h.apply (0, x)).entry i j).re

/-- No dependence of the degree-zero equation on ink for fixed bed. -/
theorem fixed {t : Tune} {σ : Type} [Finite σ] (s : Score t) {i j : Score.Ink t σ}
    (e : i.lead = j.lead) :
    s.e i Set.univ 0 = s.e j Set.univ 0 := by
  have h : s.dens i 0 = s.dens j 0 := by
    apply Logic.dens_causal
    intro n hn
    rw [le_zero_iff.mp hn, Score.fabric_zero, Score.fabric_zero, e]
  change Clocks.before _ (s.dens i 0) = _
  rw [h]; rfl

end

open Radial

abbrev relay (d : Docket) := d.relay d.y .empty

abbrev now := Docket.here (0 : K)

/-- Play a pair on the two signs. -/
abbrev Marker.play (m : Marker) (d : Docket) (g : Sheet) (c : Bool → Voice) :
    Plays d.plan (d.letter d.y) ℕ Unit :=
  (d.screenplay (m.pen c) g).plays

theorem Marker.bed (m : Marker) (d : Docket) (g c) {n} (hn : n ≠ 0) :
    (m.play d g c now).bed n = 0 := by
  classical
  exact (Series.single_apply 0 _ n).trans (ite_eq_right hn)

theorem Marker.lead (m : Marker) (d : Docket) (g c) :
    (m.play d g c).lead now = Crew.complexify (slice g 0) :=
  congrFun (d.screenplay _ _).lead _

variable [Pen.Press] [Pen.Chief] {P : Pier}

/-- All arrangements for reading a family of effective equations. -/
structure Session (V : Vega P) (d : Docket) (m : Marker) where
  u : User (relay d)
  check : d.Check d.y u
  valid : d.Valid
  bills : d.Bills d.y
  sponsor : Sponsor d m (relay d).stamps
  width : Width P d.y.x
  rated : u.Rated 0

namespace Session

variable {V : Vega P} {d : Docket} {m : Marker}

theorem start [ReceiptTheory] [Crown.Theory] [Performance]
    (V : Vega P) (h : d.Ready) (b : d.Bills d.y) (a : m.cell ∈ d.cells .now)
    (s : m.Suited d.y) (w : Width P d.y.x) : Nonempty (Session V d m) := by
  obtain ⟨u, r⟩ := h.check b
  obtain ⟨_, f⟩ := r.booking.build r.license (relay d).allows_zero
  exact ⟨u, r, h.toValid, b, ⟨s, a, Stamps.good_badge ..⟩, w, f.rated⟩

variable (s : Session V d m)

abbrev star := s.sponsor.star

/-- Full equation in stamps and clocks. -/
abbrev series (g : Sheet) (c : Bool → Voice) :=
  (s.u.score now).e (s.u.ink 0 (m.play d g c) now) Set.univ

/-- Head term in the real effective equation. -/
def front (g : Sheet) (c : Bool → Voice) : Layer :=
  project (s.series g c s.star.head)

theorem estate (g c) :
    slice (d.estate (m.pen c) g) 0 = project ((s.series g c).eval d.y.depth) := by
  funext x
  change ((d.film (m.pen c) g 0).1 x).map _ = _
  rw [Docket.film_reply s.valid s.bills s.u]
  rfl

theorem degree_zero (g c c') : s.series g c 0 = s.series g c' 0 :=
  fixed _ rfl

variable {g g' : Sheet} {c c' : Bool → Voice} {n : MI (d.letter d.y)}

theorem use (hg : d.Trusted g) (hc : ∀ b, Soft V (c b)) :
    s.u.Use (m.play d g c) :=
  s.check.buy ((s.sponsor.suited.valid s.width).usable hc) hg

/-- Settlement via scenario replay. -/
theorem settled [Pay] (hg : d.Trusted g) (hc : ∀ b, Soft V (c b)) (hn : n.size ≤ d.y.depth)
    (ne : s.series g c n ≠ 0) : Pen.Settled (n ∘ s.star.stamp) := by
  have stereo : s.u.Stereo (m.play d g c) := {
    licensed := s.check.license
    booking := s.check.booking
    playsUse := s.use hg hc
    ports := fun _ _ _ => rfl
    stage := fun _ _ _ _ => rfl
    single := fun h => (d.cells.no_guest h).elim
    guest := fun h => (d.cells.no_guest h).elim
    tone := fun h => (d.cells.no_tone h).elim
    plays := fun _ _ _ => rfl
    ether := Docket.relay_fixed }
  have quiet : s.u.Quiet := fun _ _ _ h => s.check.fixed h
  refine (stereo.final quiet).e (i := s.sponsor.leaf) hn ⟨?_, ?_⟩ ne
  · intro j _ ne
    obtain rfl : j = 0 := by_contra fun h => ne (m.bed _ _ _ h)
    rfl
  · intro h; exact (d.cells.no_tone h).elim

theorem bill (g : Sheet) (hc : ∀ b, Soft V (c b)) {r} (hr : 0 ≤ r) :
    s.u.Bill (m.play d g c) now (relay d).D (s.star.wage r) where
  down := s.check.license.down
  through := Set.Subset.rfl
  marked :=
    ⟨fun i _ => ⟨fun j _ => s.sponsor.pay hr i j,
      fun l e b z => s.sponsor.ink hc hr i l 0 e b z⟩,
      fun h => (d.cells.no_guest h).elim⟩
  bed _ hn := by rw [Marker.bed _ _ _ _ hn]; exact Price.zero
  tone _ _ h := (d.cells.no_tone h).elim

abbrev tax (d : Docket) := (relay d).meter.tax

theorem delta (hg : d.Trusted g) (hg' : d.Trusted g')
    (hc : ∀ b, Soft V (c b)) (hc' : ∀ b, Soft V (c' b))
    {r w} (hr : 0 ≤ r) (bed : Price (tax d + w) (g - g'))
    (ink : ∀ (i : d.plan.Leaf) (l : (i.staff (light d)).Lane) e b z,
      Price (s.star.wage r ((relay d).stamps.pen i
        (.marker ((i.staff (light d)).batch l) b)) + w)
        (m.pen c 0 i.stand i.cell l e b z - m.pen c' 0 i.stand i.cell l e b z))
    (hn : n.size ≤ d.y.depth) (ne : n ≠ 0) :
    Price (w + s.star.payout (tax d) r n) (s.series g c n - s.series g' c' n) := by
  have close : (relay d).Close (m.play d g c) (m.play d g' c') now
      (relay d).D (s.star.wage r) w := {
    lead := by
      rw [Marker.lead, Marker.lead]
      intro x i j
      change Price _ ((g (0, x) i j : KC) - (g' (0, x) i j : KC))
      rw [← KC.ofK_sub]
      exact ((bed.apply _).entry i j).ofK
    bed := by
      intro j _ nj
      rw [m.bed _ _ _ nj, m.bed _ _ _ nj, sub_self]
      exact Price.zero
    pen := fun i _ l => ink i l
    tone := fun _ _ h => (d.cells.no_tone h).elim }
  rw [add_comm]
  exact (s.rated.delta (s.use hg hc) (s.use hg' hc') (s.bill _ hc hr)
    (s.bill _ hc' hr) close hn ne).e isLowerSet_univ

theorem in_cap : s.star.head ∈ (relay d).D :=
  s.star.head_size.le.trans (depth d.y)

theorem change_bed (hg : d.Trusted g) (hg' : d.Trusted g') (hc : ∀ b, Soft V (c b))
    (cost : Price (chip d.y) (g - g')) :
    Price (4 * coin d.y + d.y.x) (s.front g c - s.front g' c) := by
  rw [front, front, ← map_sub]
  apply project_price
  obtain ⟨a, b⟩ := s.star.bed (tax_gap d.toRoster) le_rfl
  rw [add_comm] at a
  refine (s.delta hg hg' hc hc le_rfl (cost.mono a) ?_ s.in_cap s.star.head_ne).mono b
  intros; rw [sub_self]; exact Price.zero

theorem read [Pay] (hg : d.Trusted g) {u v : Voice} (hu : Soft V u) (hv : Soft V v)
    {p} (h : Price p (v - u)) :
    Price (4 * coin d.y + d.y.x + p)
      ((slice (d.estate (m.mark v) g) 0 - slice (d.estate (m.mark u) g) 0) -
        (s.front g (fun _ => v) - s.front g (fun _ => u))) := by
  rw [Marker.mark, Marker.mark, s.estate, s.estate, front, front,
    ← map_sub, ← map_sub, ← map_sub]
  apply project_price
  refine s.star.read (tax_gap d.toRoster) le_rfl _ _ (s.degree_zero ..) ?_ ?_
  · intro j hj ne
    by_cases e : s.series g (fun _ => v) j = 0
    · exact s.settled hg (fun _ => hu) hj (ne.symm.trans_eq e)
    · exact s.settled hg (fun _ => hv) hj e
  · intro j hj ne r hr
    exact s.delta hg hg (fun _ => hv) (fun _ => hu) hr
      (by rw [sub_self]; exact Price.zero)
      (fun i l => s.sponsor.ink_change h r i l 0) hj ne

end Session

set_option backward.isDefEq.respectTransparency.types false in
/-- Taking just the tile mean realizes a delivery. -/
theorem Site.receive [IntegrationTheory] {t : Tune} (i : t.Seat .pen)
    {y : Year} (s : Site y) (c : Bool → Voice)
    {R : GM t.key} (reg : Lifts R)
    (sold : ∀ θ : Clocks t.key, ∃ f : WZ.Coupon (s.slip c (θ i.tile 0)),
      f.Good ∧ freeze R θ = f.vac) (x) :
    ∃ F, s.Delivery c x F ∧ integralZ unitZ F = Clocks.mean i.tile R (0, x) := by
  let θ (z : Fin 1 → K) : Clocks t.key := Function.update 0 i.tile z
  have dial : Lifts θ := by
    apply LiftsOn.pi
    intro j
    by_cases h : j = i.tile
    · subst j; simp only [θ, Function.update_self]; exact LiftsOn.id
    · simp only [θ, Function.update_of_ne h]; exact .const _
  have reg' : Lifts (fun z => R (θ z, x)) :=
    reg.comp (dial.pair (.const x)) (Set.mapsTo_univ ..)
  let e (z : K) : Fin 1 → K := fun _ => z
  have re : Cart.Reindex e := by
    refine ⟨⟨fun _ => (), fun _ => ⟨0, ()⟩, ?_, ?_⟩, fun _ _ => rfl⟩
    · rintro ⟨j, _⟩; fin_cases j; rfl
    · intro; rfl
  refine ⟨_, ⟨?_, ?_⟩, unitZ_reindex (B := Fin 1 → K) re (reg'.restrict _)⟩
  · exact reg'.comp (LiftsOn.pi (fun _ => .id)) (Set.mapsTo_univ _ _)
  · intro z
    have g := sold (θ (e z))
    rw [show θ (e z) i.tile 0 = z by unfold θ; rw [Function.update_self]] at g
    obtain ⟨f, h, h'⟩ := g
    exact ⟨f, h, congrFun h' x⟩

end

open Ultra ZoomCalc Cal Polaris Silo Crown Counter Marshal Radial
variable [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]
variable {P : Pier} {V : Vega P} {d : Docket} {m : Marker} {g : Sheet}
/-! ## The leading calculation, with isolated coupons -/

namespace Session
variable (s : Session V d m) {c : Bool → Voice}

/-- Purchase just this pair; can distinguish either of the
two signs. -/
abbrev order (n : Bool) : WZ.Order s.u :=
  ⟨now, s.sponsor.leaf, batch d.y, n⟩

theorem order_head (n) : (s.order n).d = s.star.head := by
  rw [s.star.head_def]
  change Pen.singleHead s.star.stamp (true, tail d.y) n = _
  rw [Pen.singleHead]
  exact ite_eq_left (muted d.y)

theorem order_front (n) (c : Bool → Voice) :
    s.front g c = project ((s.order n).finalE (m.play d g c)) := by
  rw [front, ← s.order_head n]
  rfl

theorem isolated (n) (hg : d.Trusted g) (hc : ∀ b, Soft V (c b)) :
    (s.order n).Isolated (m.play d g c) where
  use := s.use hg hc
  bed _ := m.bed d g c
  tone h := (d.cells.no_tone h).elim

/-! ### Linearity -/

variable {I : Type} [Fintype I]

theorem relation (n : Bool) (a : I → K) (c : I → Bool → Voice)
    (h : ∑ i, a i • c i n = 0) (h' : ∀ i j, c i (!n) = c j (!n)) (θ) :
    (s.order n).Linearity (fun i => a i) (fun i => m.play d g (c i)) θ := by
  constructor
  · intro j _ e
    funext z
    have eq := congrFun (congrFun h e) z.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eq ⊢
    let k := m.coeff .now m.cell j
    change ∑ i, (a i : KC) * ↑(k * c i n e z.2) = 0
    simp only [← KC.ofK_mul, ← KC.ofK_sum, mul_left_comm _ k, ← Finset.mul_sum]
    rw [eq, mul_zero, KC.ofK_zero]
  · intro _ j _ e i i'
    funext z
    exact congrArg (fun u : Voice => ((m.coeff .now m.cell j * u e z.2 : K) : KC)) (h' i i')

variable [WZ.BuyerTheory]

theorem sold (n) : (s.order n).Sold :=
  WZ.BuyerTheory.sold _ s.check.license s.check.booking (by rw [s.order_head]; exact s.in_cap)

theorem linear (n : Bool) (hg : d.Trusted g) (a : I → K) (c : I → Bool → Voice)
    (hc : ∀ i b, Soft V (c i b)) (h : ∑ i, a i • c i n = 0)
    (h' : ∀ i j, c i (!n) = c j (!n)) :
    ∑ i, a i • s.front g (c i) = 0 := by
  have e : ∑ i, algebraMap K KC (a i) • (s.order n).finalE (m.play d g (c i)) = 0 :=
    (s.sold n).linear_final (fun i => s.isolated n hg (hc i)) (fun _ _ => rfl)
      (fun _ => s.relation n a c h h' _)
  simp only [algebraMap_smul] at e
  simp only [s.order_front n, ← map_smul, ← map_sum, e, map_zero]

theorem split (n : Bool) (hg : d.Trusted g) (u v w : Bool → Voice)
    (hu : ∀ b, Soft V (u b)) (hv : ∀ b, Soft V (v b)) (hw : ∀ b, Soft V (w b))
    {a : K} (h : v n - u n = a • w n)
    (eu : u (!n) = v (!n)) (ew : w (!n) = v (!n)) :
    s.front g v - s.front g u = a • s.front g w := by
  let c := ![v, u, w]
  have hc : ∀ i b, Soft V (c i b) := by
    intro i
    fin_cases i
    · exact hv
    · exact hu
    · exact hw
  have fixed : ∀ i, c i (!n) = v (!n) := by
    intro i
    fin_cases i
    · rfl
    · exact eu
    · exact ew
  rw [← sub_eq_zero] at h ⊢
  have l := s.linear n hg ![1, -1, -a] c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    show ![1, -1, -a] 2 = -a from rfl, one_smul, neg_smul, ← sub_eq_add_neg] at l
  exact l h (fun i j => (fixed i).trans (fixed j).symm)

abbrev duet (u v : Voice) (n : Bool) : Voice := cond n v u

omit [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [WZ.BuyerTheory] in
theorem duet_soft {u v : Voice} (hu : Soft V u) (hv : Soft V v) : ∀ n, Soft V (duet u v n)
  | false => hu
  | true => hv

/-- Leading mixed response. -/
abbrev duetFront (g : Sheet) (u v : Voice) : Layer := s.front g (duet u v)

omit [WZ.BuyerTheory] in
theorem duet_diag (u : Voice) : s.duetFront g u u = s.front g (fun _ => u) := by
  have e : duet u u = fun _ => u := funext (by rintro (_|_) <;> rfl)
  rw [duetFront, e]

theorem expand (hg : d.Trusted g) {u v w} (hu : Soft V u) (hv : Soft V v) (hw : Soft V w)
    {a : K} (h : v - u = a • w) :
    s.duetFront g v v - s.duetFront g u u =
      a • (s.duetFront g w v + s.duetFront g u w) := by
  rw [← sub_add_sub_cancel _ (s.duetFront g u v), smul_add]
  exact congrArg₂ (· + ·)
    (s.split false hg _ _ _ (duet_soft hu hv) (duet_soft hv hv) (duet_soft hw hv) h rfl rfl)
    (s.split true hg _ _ _ (duet_soft hu hu) (duet_soft hu hv) (duet_soft hu hw) h rfl rfl)

end Session

/-! ### Booking a site -/

/-- Site at the base slice. -/
def site (d : Docket) (j : Year.Cell) : Site d.y where
  cell := j
  leaf := (d.scene .now).leaflet
  snap := (d.lobby .now 0).snap (d.scene .now).leaflet d.y.menu j
  Λ := d.lam

abbrev stripe (d : Docket) (j : Year.Cell) := (site d j).marker

abbrev vanilla (d : Docket) := d.nom .now

namespace Session

variable {j : Year.Cell} (s : Session V d (stripe d j)) {c : Bool → Voice}

theorem slip_eq (θ) :
    (s.order false).slip ((stripe d j).play d (vanilla d) c) θ =
      (site d j).slip c (θ (s.order false).i.seat.tile 0) := by
  have e : (s.order false).venue ((stripe d j).play d (vanilla d) c) =
      (site d j).snap.nominal :=
    (stripe d j).lead d (vanilla d) c
  unfold WZ.Order.slip
  rw [e]
  rfl

variable [WZ.BuyerTheory] [IntegrationTheory]

theorem delivered (hg : d.Trusted (vanilla d)) (hc : ∀ b, Soft V (c b)) (x) :
    ∃ F, (site d j).Delivery c x F ∧
      s.front (vanilla d) c x = (integralZ unitZ F).map KC.re := by
  have sold := s.sold false
  have iso := s.isolated false hg hc
  obtain ⟨_, r⟩ := sold.wide iso
  obtain ⟨F, hf, e⟩ := (site d j).receive (s.order false).i.seat c r.lifts (fun θ => by
    have h := sold.coupon iso θ
    rw [s.slip_eq] at h
    exact h) x
  refine ⟨F, hf, ?_⟩
  rw [s.order_front false, sold.tile iso (fun _ _ _ => rfl), e]
  rfl

variable [ArcTheory] [TransferTheory] [FilterTheory] [ElemTheory]
    [GenericAPI.BoundTheory] [Dict.Theory]

theorem ray (r : (site d j).Ready V) (hn : d.Trusted (vanilla d)) (hg : d.Trusted g)
    (h : Price (chip d.y) (g - vanilla d)) (hc : ∀ b, Soft V (c b))
    {x} (hx : (site d j).snap.Clean x) :
    Price (4 * coin d.y + d.y.x)
      (s.front g c x - (-mon (4 * coin d.y)) • chord V (c false) (c true) x) := by
  obtain ⟨_, hd, e⟩ := s.delivered hn hc x
  rw [← sub_add_sub_cancel _ (s.front (vanilla d) c x)]
  exact ((s.change_bed hg hn hc h).apply x).add (by rw [e]; exact r.bill hc hd hx)

theorem readout [Pay] (r : (site d j).Ready V) (hn : d.Trusted (vanilla d)) (hg : d.Trusted g)
    (h : Price (chip d.y) (g - vanilla d))
    (clean : ∀ x ∈ P.hall 17, (site d j).snap.Clean x)
    {earn} (pay : earn ≤ d.y.x) :
    Readout V (4 * coin d.y) earn
      (fun u => slice (d.estate ((stripe d j).mark u) g) 0) (s.duetFront g) where
  high hu hv _ p := by
    rw [s.duet_diag, s.duet_diag]
    exact (s.read hg hu.soft hv.soft p).mono (by karith [pay])
  expand hu hv hw e := s.expand hg hu hv hw e
  match_ray hu hv x hx := (s.ray r hn hg h (duet_soft hu hv) (clean x hx)).mono
    (by karith [pay])

end Session

/-! ## Insertion -/

theorem footage [Marshal.Theory] (r : d.Ready) {i} (hi : d.Charged i) (hg : d.Trusted g) :
    Lifts (slice (d.estate i g) 0) := by
  have h := (r.paid hi hg).width r.toValid.band_top hi.toUsable.thin hg.width
  exact h.estate.lifts.comp ((LiftsOn.const 0).pair .id) (Set.mapsTo_univ ..)

/-- Cases eligible to precede the insertion. -/
structure Early (d : Docket) (cs : Cells) : Prop where
  sub : cs ≤ d.cells
  gaps {i j} : j ∈ d.cells i → j ∉ cs i → i = .now ∧ j.rank = 9

variable {cs : Cells}

omit [Pen.Chief] in
theorem Early.erase (e : Early d cs) : d.Erasure 0 0 Set.univ (5 * coin d.y) cs where
  sub := e.sub
  stable := by unfold Docket.Stable Pen.Snap.Stable; intros; trivial
  omit_cell i j hj no := by
    obtain ⟨rfl, sp⟩ := e.gaps hj no
    right; right; intro l
    cases b : (d.panel 0 0 .now j).staff.muted l
    · exact .inl (erase_gap d.y j sp _ b)
    · exact .inr ⟨rfl, rfl⟩

abbrev past (d : Docket) (cs : Cells) (g : Sheet) :=
  slice ((d.sparse cs).estate 0 g) 0

abbrev present (d : Docket) (m : Marker) (g : Sheet) (u : Voice) :=
  slice (d.estate (m.mark u) g) 0

theorem Early.beginning [CouponTheory] (e : Early d cs)
    (r : d.Ready) (m : Marker) (hg : d.Trusted g) :
    Price (5 * coin d.y) (present d m g 0 - past d cs g) := by
  obtain ⟨-, h, h'⟩ := schedule d.y
  have era := r.erase (.zero d) (h.trans h') (fun _ _ => Set.subset_univ _) e.erase
  have p := ((era.compare hg (hg.sparse e.sub)).congr
    (fun _ _ => rfl) (5 * coin d.y + d.y.crewTax)).estate
  rw [add_sub_cancel_right, min_self] at p
  rw [present, m.mark_zero]
  exact fun x => p x trivial

variable {j : Year.Cell}

/-- Setup for the full analysis. -/
structure Concert (V : Vega P) (d : Docket) (cs : Cells) (j : Year.Cell) : Prop where
  ready : d.Ready
  bills : d.Bills d.y
  active : j ∈ d.cells .now
  today : (site d j).Ready V
  width : Width P d.y.x
  early : Early d cs
  nominal : d.Trusted (vanilla d)

namespace Concert
variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [Dict.Theory]
variable (k : Concert V d cs j)
include k

theorem suited : (stripe d j).Suited d.y :=
  k.today.prepared.1

theorem valid : (stripe d j).Valid P d := k.suited.valid k.width

variable [ArcTheory] [TransferTheory] [FilterTheory] [WZ.BuyerTheory]
  [ReceiptTheory] [Crown.Theory] [Pay] [Performance]
  [CouponTheory] [Marshal.Theory]

/-- Full guarantee on writing voices on insertion. At every trusted,
high-priced bed: absolute estimate on insertion; exact quadratic
reading with precision on changes; match at clean points in the slabs. -/
theorem perform (hg : d.Trusted g) (h : Price (chip d.y) (g - vanilla d))
    (clean : ∀ x ∈ P.hall 17, (site d j).snap.Clean x) {earn} (pay : earn ≤ d.y.x) :
    Output V (4 * coin d.y) earn (past d cs g) (present d (stripe d j) g) where
  before := footage (k.ready.sparse k.early.sub) (.zero _) (hg.sparse k.early.sub)
  after hu := footage k.ready (k.valid.charged hu) hg
  start := (k.early.beginning k.ready _ hg).mono (by karith [pay, d.y.pos, cash d.y])
  quad := by
    obtain ⟨s⟩ : Nonempty (Session V d (stripe d j)) :=
      Session.start V k.ready k.bills k.active k.suited k.width
    exact ⟨_, s.readout k.today k.nominal hg h clean pay⟩

end Concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs
