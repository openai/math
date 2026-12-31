module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff.Intake
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff.Lock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Rotor.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Gold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Between annuli

At the block zoom, an annulus construction passes through stages:
* bare while tuning, from a choice of metrics behind `Gold` (or
  `DiskBase` for private),
* still bare, on main, as we allow adjustments,
* finalized (a metric chosen after substantial further construction).

Here are common rules and estimates for moving between stages.

* `Tender` to `Flying`: on one metric, increasingly outfitted.
  `Flying.ready`: after successful tuning and in bare mode,
  the `Kit` glider geometry.
* `Change`: prices to change the metric.
  `Tender.change`: preserve low tests.
  `Flying.carry`: including low orbit estimates and tuning.
  `Flying.compare`: the old and new annulus.
* `ShineOn`: preparing uniform bounds at finalization.

`feed` sets up the engine, even in other zooms. General `prime`
gets to the `Primed` stage which gives engine fuel.

# Tuning on the bare metric

We have the metric inputs (`Gold` or `DiskBase`). Put them into
a family of bare metrics on the knobs. On the tuning region
they are already `Flying`, so in particular we recover the
shell geometry. By vacuum and vanishing twist, we can measure
increments with `Rotor`, thus we can tune (`Strings.harp`).
Finally we have geometry on main also through adjustments.

# Launching the naked fleet

We now make the actual selections of bare annuli, including a first
junction spot. Besides the immediate guarantees (as in `Kit`), we
prepare for finalization with a `Launch` guarantee: keeping track
of a route and engine and of detailed arithmetic at the first spot.

For main, the choice has to be in two parts: giving `Tuned`, then
after seeing an adjustment and marks, giving `BareMain`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Filter Stage Motor

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

/-- Widths for metrics: Cartesian, then meridian. -/
def cost (l : Lane) : Mode → ℝ
  | .bare => s 403
  | .final => inputWidth l

def wet (l : Lane) : Mode → ℝ
  | .bare => s 280
  | .final => inputWidth l

/-- Width after running the orbit construction. -/
abbrev slipstream (l : Lane) (k : Mode) := 10^10 * wet l k

/-- Tolerance charge for a change. -/
abbrev toll (l : Lane) (k : Mode) := 10^13 * cost l k

variable {l : Lane} {k : Mode}

theorem costs (l k) :
    s 403 ≤ cost l k ∧ s 280 ≤ wet l k ∧ wet l k ≤ cost l k := by
  cases k with
  | bare => exact ⟨le_rfl,le_rfl,by simp only [wet,cost]; price []⟩
  | final =>
    cases l <;> simp only [cost,wet,inputWidth] <;> exact ⟨by price [], by price [], le_rfl⟩

theorem wet_pos (l k) : 0 < wet l k := lt_of_lt_of_le (by price []) (costs l k).2.1
theorem cost_pos (l k) : 0 < cost l k := (wet_pos l k).trans_le (costs l k).2.2
theorem cost_bank (l k) : DVal ≤ cost l k := le_trans (by price []) (costs l k).1

theorem room (P : Pattern) (k) :
    slipstream P.lane k ≤ P.rollWidth k ∧ cost P.lane k ≤ P.width k := by
  cases k with
  | bare =>
    simp only [Pattern.rollWidth,Pattern.width,slipstream,wet,cost]
    exact ⟨by price [],by price []⟩
  | final =>
    change _ ∧ cost P.lane .final ≤ 10^10 * cost P.lane .final
    exact ⟨le_rfl,le_mul_of_one_le_left (cost_pos _ _).le (by norm_num)⟩

theorem core_valid : Magnitude.base.Valid 1 where
  weight := zero_le_one
  exactPrice p := by rw [one_mul]; exact .mon _
  pos := mon_pos
  zero := mon_zero
  add := mon_add
  anti := mon_strictAnti

variable [Ridge] [Loop]
variable {u : Route l}

def manifest (u : Route l) (a : BeltR) (b : Boost ℝ) (μ : Sheet ℝ) : Stock :=
  ⟨a,b,u.c.run μ⟩

/-- Feed an engine given the choice of raw dressed sheet. -/
def feed [Zoom] (u : Route l) (m : Magnitude) (b : Boost K) (g : MetricK)
    (A : Hy BeltR) (B : Hy (Boost ℝ)) (μ : Hy (Sheet ℝ)) : Engine :=
  ⟨m,g,b,manifest u A B μ,u.h.base⟩

theorem prime [Zoom] (c : Calibrated u)
    {m : Magnitude} {b : Boost K} {g : MetricK} {t : ℝ}
    {A B} (valid : m.Valid t)
    (l₁ : Belt.Link ⟨m,l⟩ A) (l₂ : b.Link B)
    (sym : Symmetries g (patch ⟨m,l⟩ u.big))
    (rate : Rate (t * cost l k) (patch ⟨m,l⟩ u.big) g)
    (p : Paid u (m.pow u.P.depth) (Belt.met ⟨m,l⟩ g) (b.pp ⟨m,l⟩ g))
    {μ} (raw : Header u.h (t * wet l k) (b.pp ⟨m,l⟩ g) μ) :
    Primed u t k (t * wet l k) (feed u m b g A B μ) := by
  have sub : patch ⟨m,l⟩ u.h ⊆ patch ⟨m,l⟩ u.big := patch_mono c.sub_hull
  obtain ⟨r,j⟩ := room u.P k
  have j' := mul_le_mul_of_nonneg_left j valid.weight
  exact {
    fed := ⟨μ,⟨raw,p.near⟩,rfl⟩
    mag := valid
    belt := l₁
    boost := l₂
    region := rfl
    symmetries := sym_restrict sym sub
    rate := (rate.restrict sub).mono j'
    det := p.det
    gentle := p.gentle
    costs := ⟨by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left r valid.weight,
      (mul_le_mul_of_nonneg_left (costs l k).2.2 valid.weight).trans j'⟩
  }

def laneBelt (l : Lane) : Hy BeltR := fun [i : UIdx] => BeltR.world i l

def repBoost (b : Boost K) : Hy (Boost ℝ) := ⟨rep b.ut,rep b.uz,rep b.vz⟩

def engine (u : Route l) (b : Boost K) (g : MetricK) (μ : Hy (Sheet ℝ)) :=
  feed u .base b g (laneBelt l) (repBoost b) μ

local notation "C" => Belt.base

omit [Ridge] [Loop] in
theorem lane_link (l) : (C l).Link (laneBelt l) :=
  ⟨fun _ => (Reads.mon _).congr (.of_forall (stepR_eq _)),.of_forall rfl⟩

omit [Ridge] [Loop] in
theorem repBoost_link (b) : Boost.Link b (repBoost b) :=
  ⟨.rep _,.rep _,.rep _⟩

/-- Metric registration, including through the patch (larger hull). -/
structure Wharf (u : Route l) (k : Mode) (g : MetricK) : Prop where
  sym : Symmetries g (patch (C l) u.big)
  cartesian : Adapted (cost l k) (patch (C l) u.big) g
  weld : Adapted (wet l k) u.hull ((C l).met g)

/-- With boost and price controls. -/
structure Tender (u : Route l) (k : Mode) (b : Boost K) (g : MetricK) : Prop
    extends Wharf u k g where
  sized : b.Sized (C l)
  strength : Strength (yard l) (patch (C l) u.big) g
  silk : Silk u (C l).len u.P.depth ((C l).met g)
  fresh : Fresh u (b.pp (C l) g)

/-- With representative choice, ready to run. -/
structure Booked (u : Route l) (k : Mode) (b : Boost K) (g : MetricK) (μ : Hy (Sheet ℝ)) : Prop
    extends Tender u k b g where
  head : Header u.h (wet l k) (b.pp (C l) g) μ

/-- Also ghost control. -/
structure Flying (u : Route l) (k : Mode) (b : Boost K) (g : MetricK) (μ : Hy (Sheet ℝ)) : Prop
    extends Booked u k b g μ where
  ghost : Ghost u.c u.h (slipstream l k) (engine u b g μ).roll

/-- Some immediate size tests, with common bound `H`. -/
structure ShineOn (u : Route l) (b : Boost K) (H : ℝ) : Prop where
  one : 1 ≤ H
  fee : 2 / u.δ < H
  ut : Engine.Interior (K.real H) (b.ut * hZ / (C l).len)
  uz : Engine.Interior (K.real H) (b.uz * hZ / (C l).len)
  vz : Engine.Interior (K.real H) (b.vz / hZ / (C l).len)

/-- Representative choice for bare. -/
def bare (u : Route l) (b : Boost K) (g : MetricK) : Hy (Sheet ℝ) :=
  Classical.epsilon (α := Hy (Sheet ℝ)) (Header u.h (wet l .bare) (b.pp (C l) g))

variable {g g' : MetricK} {b : Boost K} {μ μ' : Hy (Sheet ℝ)} {H : ℝ}

theorem Wharf.pp (w : Wharf u k g) (b : Boost K) :
    Adapted (wet l k) u.hull (b.pp (C l) g) := pp_ad b w.weld

theorem Tender.rich [GenericTheory] [TransferTheory] (t : Tender u k b g)
    (c : Calibrated u) :
    Rich u (C l).len (mon u.P.depth) ((C l).met g) (b.pp (C l) g) :=
  Skiff.rich c (mon_pos _) (.mon _) t.fresh t.silk

variable [Belt.Geometry]

theorem Calibrated.slip (c : Calibrated u) :
    Slip (C l) u.big DVal := ⟨Belt.Geometry.base _, c.hull_box _⟩

theorem Calibrated.big_bank (c : Calibrated u) (k) :
    Bank (cost l k) (patch (C l) u.big) :=
  c.slip.bank.mono (cost_bank _ _)

theorem len_price (l) : ExactPrice DVal (C l).len := (Belt.Geometry.base _).len_price

theorem yard_price (l) : Price 0 (yard l) :=
  ((len_price l).div (ExactPrice.mon hVal)).price.mono (by price [])

theorem Tender.trim (t : Tender u k b g) :
    Trim (C l) b := ⟨t.sized,mon_pos _,(Belt.Geometry.base _).len_pos⟩

theorem Tender.shine_on (t : Tender u k b g) :
    ∀ᶠ H in atTop, ShineOn u b H := by
  filter_upwards [eventually_ge_atTop 1,eventually_gt_atTop (2 / u.δ),
    t.trim.ut.interior,t.trim.uz.interior,t.trim.vz.interior] with _ i f r s t
  exact ⟨i,f,r,s,t⟩

theorem Wharf.pair [AxK.Theory] (w : Wharf u k g)
    (c : Calibrated u) (b : Boost K) : Paired u.h (b.pp (C l) g) :=
  fun z hz => c.slip.paired w.sym b z (c.sub_hull hz)

theorem Tender.book_bare [FilterTheory] [AxK.Theory] (t : Tender u .bare b g)
    (c : Calibrated u) :
    Booked u .bare b g (bare u b g) := by
  refine ⟨t,?_⟩
  exact Classical.epsilon_spec (realize c.sound.safe (wet_pos l .bare).le
    ((t.pp b).restrict c.sub_hull) (t.pair c b))

section

variable [GenericTheory] [TransferTheory]

theorem Booked.primed (t : Booked u k b g μ) (c : Calibrated u) :
    Primed u 1 k (wet l k) (engine u b g μ) := by
  rw [← one_mul (wet l k)]
  refine prime c core_valid (lane_link l) (repBoost_link b) t.sym ?_
    ((t.rich c).paid c) ?_
  · rw [one_mul]
    exact t.strength.rate t.cartesian (c.big_bank k) (cost_pos _ _).le
  · rw [one_mul]
    exact t.head

theorem Booked.fed (t : Booked u k b g μ) (c : Calibrated u) :
    Fed u (wet l k) (engine u b g μ) :=
  (t.primed c).fed

variable [ArcTheory] [Board.Theory]

theorem Booked.fueled (t : Booked u k b g μ) (c : Calibrated u) :
    (engine u b g μ).Fueled u.P 1 k :=
  (t.primed c).fueled c
end

omit [Ridge] [Loop] [Belt.Geometry] in
theorem shadow_h : Shadows hZ 0 :=
  ((Price.mon hVal).high (by price [])).shadows

theorem Flying.lit [TransferTheory]
    (t : Flying u k b g μ) (c : Calibrated u)
    (f : ShineOn u b H) {p} (s : Shadows p u.h.p) :
    (engine u b g μ).Lit u.P (K.real H) p :=
  c.lit t.ghost s f.ut f.uz f.vz (parallel t.trim c shadow_h t.silk t.fresh)

section
variable [GenericTheory] [TransferTheory] [ArcTheory] [Board.Theory]

theorem Flying.thrust [FilterTheory] [IntegrationTheory]
    (t : Flying u k b g μ) (c : Calibrated u)
    (f : ShineOn u b H) {m} (marks : Marks u m)
    (zones : Zones l u.h (engine u b g μ).roll m.p₀) :
    (engine u b g μ).Thrust u.P (K.real H) m := by
  refine c.thrust rfl (t.fueled c) t.ghost zones ?_ marks f.fee
  exact ((t.trim.prices (len_price l) (ExactPrice.mon _)).1.low.mono (by price []))

variable [Forecast] [Motor.Theory]

theorem Flying.runs
    (t : Flying u k b g μ) (c : Calibrated u)
    {m : Motor.Mark K} (s : Shadows m.p₀ u.h.p) :
    (engine u b g μ).Runs u.P 1 k m := by
  obtain ⟨_,f⟩ := t.shine_on.exists
  obtain ⟨_,d⟩ := Motor.Theory.motor _ c.valid
  exact d.runs f.one rfl (t.fueled c) (t.lit c f s)

theorem Flying.ready [FilterTheory] [IntegrationTheory]
    (t : Flying u .bare b g μ) (c : Calibrated u)
    (ship : Ship l g)
    {m} (marks : Marks u m) (p : m.pdag = m.p₀)
    (zones : Zones l u.h (engine u b g μ).roll m.p₀) :
    (engine u b g μ).Ready u.P m := by
  obtain ⟨_,f⟩ := t.shine_on.exists
  obtain ⟨_,d⟩ := Motor.Theory.motor _ c.valid
  refine d.ready f.one rfl (t.fueled c) (t.lit c f zones.amid)
    (t.thrust c f marks zones) p (fun _ hx => ?_)
  exact ship.vacuum (c.slip.area (patch_mono c.sub_hull hx))
end

/-! ## Changes to an input

Take the old annulus bare and the new one in either mode, with
fixed boost. If the price of the metric change is sufficiently
high we carry forward all the low tests. We can also compare
resulting annuli, to within a toll.
-/

structure Change (u : Route l) (k : Mode) (r : ℝ) (g' g : MetricK) : Prop where
  enough : s 450 + 2 * toll l k ≤ r
  price (x) : x ∈ patch (C l) u.big → Price r (g' x - g x)

variable {r : ℝ}

section
omit [Belt.Geometry]

omit [Ridge] [Loop] in
theorem toll_gap (l k) :
    0 < toll l k ∧ 2*hVal + 10^12*cost l k < toll l k := by
  have p : hVal ≤ cost l k := le_trans (by price []) (costs l k).1
  unfold toll
  constructor <;> linarith only [p,cost_pos l k]

theorem Change.pays (d : Change u k r g' g) :
    0 < r - toll l k ∧
    s 450 + 4 * slipstream l k ≤ r - toll l k ∧
    2 * cost l k < r ∧ 110 * wet l k < r + 2 * (-hVal) := by
  have p : 0 < hVal := by price []
  have q : (0:ℝ) < s 450 := by price []
  unfold slipstream
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    linarith only [d.enough,p,q,(toll_gap l k).2,(costs l k).2.2,cost_pos l k]

omit [Ridge] [Loop] in
theorem depth_small (P : Pattern) :
    0 ≤ P.depth ∧ P.depth ≤ s 403 := by
  unfold Pattern.depth
  split <;> constructor <;> price []

omit [Ridge] [Loop] in
theorem payout_gap (l k) (r : ℝ) :
    (r - toll l k) + 10^11 * wet l k < r + 2 * (-hVal) := by
  linarith only [(toll_gap l k).2,(costs l k).2.2,cost_pos l k]

end

theorem Change.move [ArcTheory] (d : Change u k r g' g) (c : Calibrated u)
    (i : Wharf u .bare g) (j : Wharf u k g') :
    QuietMove (yard l) (patch (C l) u.big) g' g :=
  quiet_move (yard_price _) (c.big_bank k) (cost_pos l k).le (i.cartesian.mono (costs l k).1)
    j.cartesian d.pays.2.2.1 d.price

variable [GenericTheory]

theorem Tender.pp_change (t : Tender u .bare b g)
    (c : Calibrated u) (d : Change u k r g' g) :
    ∀ z ∈ u.hull, Price (r + 2*(-hVal)) (b.pp (C l) g' z - b.pp (C l) g z) :=
  fun z hz =>
    price_pp (t.trim.basis (len_price l) (ExactPrice.mon hVal) (by price []))
      (c.slip.price_met d.price z hz)

variable [TransferTheory] [ArcTheory]

theorem Tender.change (t : Tender u .bare b g)
    (c : Calibrated u) (d : Change u k r g' g)
    (j : Wharf u k g') :
    Tender u k b g' where
  toWharf := j
  sized := t.sized
  strength := t.strength.change (d.move c t.toWharf j)
  silk := by
    obtain ⟨i,z⟩ := depth_small u.P
    obtain ⟨x,y,m⟩ := costs l k
    have h : u.P.depth + wet l k < r := by linarith only [z,x,m,d.pays.2.2.1]
    exact t.silk.change (wet_pos _ _).le ((len_price _).price.mono (by price []))
      i (t.weld.mono y) j.weld h (c.slip.price_met d.price)
  fresh := t.fresh.change c (wet_pos _ _).le ((t.pp b).mono (costs l k).2.1)
    (j.pp b) d.pays.2.2.2 (t.pp_change c d)

theorem Booked.fare (t : Booked u .bare b g μ)
    (t' : Booked u k b g' μ')
    (c : Calibrated u) (d : Change u k r g' g)
    (f x) (hx : x ∈ deck u.c u.h) :
    Price (r - toll l k)
      ((engine u b g' μ').roll.val f x - (engine u b g μ).roll.val f x) :=
  (t'.fed c).stable c ((t.fed c).mono (costs l k).2.1)
    (fun _ hz => t.pp_change c d _ (c.sub_hull hz))
    _ d.pays.1 (payout_gap _ _ _) f x hx

theorem Flying.carry [FilterTheory] (t : Flying u .bare b g μ)
    (t' : Booked u k b g' μ')
    (c : Calibrated u) (d : Change u k r g' g)
    {p₀} (z : Zones l u.h (engine u b g μ).roll p₀) :
    Flying u k b g' μ' ∧ Zones l u.h (engine u b g' μ').roll p₀ := by
  have a : slipstream l .bare ≤ slipstream l k :=
    mul_le_mul_of_nonneg_left (costs l k).2.1 (by norm_num)
  obtain ⟨i,j⟩ := z.extend t.ghost c.sound a ((t'.fed c).panel_ad c)
    (fun f x hx => (t.fare t' c d f x hx.1).mono d.pays.2.1)
  exact ⟨⟨t',i⟩,j⟩

theorem Flying.compare [Forecast] [Board.Theory] [Motor.Theory]
    (t : Flying u .bare b g μ)
    (t' : Flying u k b g' μ')
    (c : Calibrated u) (d : Change u k r g' g)
    {m m' : Motor.Mark K} (s : Shadows m.p₀ u.h.p) (s' : Shadows m'.p₀ u.h.p)
    {v : ℝ} (p : 0 < v) (gap : v ≤ r - toll l k) :
    Engine.Comparison u.P
      ((engine u b g' μ').form u.P k m').toSpine
      ((engine u b g μ).form u.P .bare m).toSpine v := by
  obtain ⟨_,w⟩ := Motor.Theory.motor _ c.valid
  refine w.compare rfl rfl (t'.runs c s') (t.runs c s) p ⟨rfl,fun f x hx => ?_⟩
  exact (t.fare t'.toBooked c d f x (c.room hx)).mono gap

end

section

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Set Stage Motor
variable [Request] [Design] [Block] [Ridge] [Loop]
variable {l : Lane} {u : Route l}

local notation "C" => Belt.base

def face (l : Lane) : ℝ :=
  if l = .main then 0.989 * hVal else s 286

def edge (l : Lane) : ℝ :=
  if l = .main then 1.989 * hVal else DVal + (s 286 : ℝ)

structure Metal (l : Lane) (g : MetricK) : Prop where
  ship : Ship l g
  weld : Weld l g (s 280)
  twist : NoTwist l g
  hess : HessCart l g
  close : ∀ z ∈ (C l).box, Price (face l) ((C l).met g z - keta 4)
  aff : ∃ c, ∀ z ∈ (C l).box, Price (edge l)
    ((C l).met g z - c - (shear (C l).len * z 0) • keta 4)

/-- Single-knob inputs. -/
structure Pearl (u : Route l) (θ : Knob) (b : Boost K) (g : MetricK) : Prop extends Metal l g where
  sized : b.Sized (C l)
  fee : ∀ z ∈ u.hull, Price (feedGrade l) (b.pp (C l) g z - u.h.target ((θ,0),z))

structure Strings (u : Route l) (b : Knob → Boost K) (g : Knob → MetricK) : Prop where
  pearl : ∀ θ ∈ Glide.knobs, Pearl u θ (b θ) (g θ)
  joint : Adapted (s 280) (Glide.knobs ×ˢ (C l).box)
    (fun x => (b x.1).pp (C l) (g x.1) x.2)

omit [Ridge] [Loop] in
theorem flat_gap (l : Lane) :
    s 285 ≤ face l ∧
    DVal + (s 285 : ℝ) + (s 280 : ℝ) < edge l := by
  unfold face edge
  split <;> exact ⟨by price [],by price []⟩

omit [Ridge] [Loop] in
set_option backward.isDefEq.respectTransparency.types false in
theorem silk_gap (P : Pattern) :
    0 < face P.lane ∧
    P.depth < DVal + face P.lane ∧
    P.depth + (s 280 : ℝ) < edge P.lane := by
  unfold face Pattern.depth Pattern.Main edge
  split <;> exact ⟨by price [],by price [],by price []⟩

omit [Ridge] [Loop] in
theorem feed_entry (l) : s 283 ≤ feedGrade l := by
  unfold feedGrade; split <;> price []

section
variable {g : MetricK} {b : Boost K} {θ : Knob}

theorem wharf (ship : Ship l g) (weld : Weld l g (s 280))
    (c : Calibrated u) : Wharf u .bare g :=
  let h : patch (C l) u.big ⊆ (C l).area := patch_mono (c.hull_box _)
  ⟨sym_restrict ship.symmetries h, ship.cart.restrict h,
    Adapted.restrict weld (c.hull_box _)⟩

theorem Metal.wharf (m : Metal l g) (c : Calibrated u) : Wharf u .bare g :=
  Skiff.wharf m.ship m.weld c

variable [ArcTheory] [Belt.Geometry]

theorem Metal.silk (m : Metal l g) (c : Calibrated u) :
    Silk u (C l).len u.P.depth ((C l).met g) := by
  obtain ⟨p,i,j⟩ := silk_gap u.P
  obtain ⟨_,h⟩ := m.aff
  exact Skiff.silk (wet_pos _ _).le (len_price l).price p i j (m.wharf c).weld
    (fun z hz => m.close z (c.hull_box _ hz)) (fun z hz => h z (c.hull_box _ hz))

theorem Metal.flat (m : Metal l g) (c : Calibrated u) :
    Rotor.Flat u.h.base ((C l).met g) (C l).len where
  close hz := (m.close _ (c.box _ hz)).mono (flat_gap l).1
  gradient {z} hz v hv := by
    obtain ⟨_,h⟩ := m.aff
    have i := grad_high (wet_pos _ _).le (m.wharf c).weld (flat_gap l).2
      (fun x hx => h x (c.hull_box _ hx)) (c.sub_hull hz) hv.price
    have p := (len_price l).low.inv.smul i.price
    rw [neg_add_cancel_left,smul_sub,smul_smul,shear,mul_assoc (C l).len,
      inv_mul_cancel_left₀ (len_price l).low.ne_zero] at p
    exact p

variable [TransferTheory]

omit [Belt.Geometry] in
theorem Pearl.near (m : Pearl u θ b g) (c : Calibrated u) (i : θ ∈ tuners)
    (z) (hz : z ∈ u.hull) :
    Price (s 283) (b.pp (C l) g z - target u.h 0 z) := by
  have t : Price (s 283) θ := by simpa using (mem_disc.mp i).price
  exact ((m.fee z hz).mono (feed_entry l)).sub_trans
    (price_target c.big (t.pair .zero) (by price []) z hz)

theorem Pearl.tender (m : Pearl u θ b g) (c : Calibrated u)
    (i : θ ∈ tuners) : Tender u .bare b g where
  toWharf := m.wharf c
  sized := m.sized
  strength := c.slip.strength m.hess
  silk := m.silk c
  fresh := fresh c (wet_pos _ _).le ((m.wharf c).pp b) (by simp only [wet]; price []) (m.near c i)

variable [GenericTheory] [AxK.Theory] [FilterTheory]

theorem Pearl.fly (m : Pearl u θ b g) (c : Calibrated u)
    (i : θ ∈ tuners) : Flying u .bare b g (bare u b g) := by
  have t := (m.tender c i).book_bare c
  have f := t.fed c
  have p : (0:ℝ) < s 280 := by price []
  have h : 0 ≤ slipstream l .bare := by simp only [slipstream,wet]; price []
  refine ⟨t,((ghost_ideal c.sound).extend h p (f.panel_ad c) ?_).1⟩
  exact fun a x hx => f.price c mem_disc_self (fun z hz => m.near c i z (c.sub_hull hz))
    _ (by simp only [slipstream,wet]; price []) (by simp only [slipstream,wet]; price []) a x hx.1

theorem Pearl.spin [Forecast] [Board.Theory] [Motor.Theory] [Rotor.Theory]
    (m : Pearl u θ b g) (c : Calibrated u) (i : θ ∈ tuners) (p)
    (h : Shadows p u.h.p) :
    let e := engine u b g (bare u b g)
    Price (s 285) (yaw u.h (C l).len e.roll p - whirl u.h e.roll p) := by
  intro e
  let p₀ := K.real u.h.p
  let n : Motor.Mark K := ⟨p₀,p₀,0,0⟩
  have r : e.Runs u.P 1 .bare n := (m.fly c i).runs c (.real _)
  let a := (e.form u.P .bare n).toSpine
  have w {p} (s : Shadows p u.h.p) : a.Wide p :=
    (s.sub (.real u.h.p)).abs.lt (.real u.W) (by rw [sub_self,abs_zero]; exact c.pos)
  have sh := r.results.shell (fun x hx =>
    let hx' := c.slip.area (patch_mono c.sub_hull (r.patch hx))
    ⟨m.ship.vacuum hx',m.twist x hx'⟩)
  rw [whirl,neg_mul,sub_neg_eq_add]
  exact Rotor.Theory.increment (lane := l) r.ready sh m.sized (m.flat c)
    p₀ p (w (.real _)) (w h)

end

/-- Engine for bare metric. -/
def sail (u : Route l) (b : Boost K) (g : MetricK) :=
  engine u b g (bare u b g)

/-- Bare and tuned. -/
structure Sailed (u : Route l) (b : Boost K) (g : MetricK) (p : K) : Prop
    extends Flying u .bare b g (bare u b g) where
  ship : Ship l g
  zones : Zones l u.h (sail u b g).roll p

section
variable [ArcTheory] [Belt.Geometry] [TransferTheory] [GenericTheory]
  [AxK.Theory] [FilterTheory] [Forecast] [Board.Theory] [Motor.Theory] [Rotor.Theory]
variable {b : Knob → Boost K} {g : Knob → MetricK}

theorem Strings.harp (s : Strings u b g) (c : Calibrated u) :
    Harp l u.c u.h (C l).len
      (fun θ => (sail u (b θ) (g θ)).roll) (fun θ => (b θ).pp (C l) (g θ)) where
  joint := s.joint.restrict (prod_mono (Subset.refl _) (c.box _))
  pair θ h := ((s.pearl θ h).wharf c).pair c _
  fee θ h z hz := (s.pearl θ h).fee z (c.sub_hull hz)
  fed θ h := (((s.pearl θ (tuner_knobs h)).fly c h).fed c).roll_eq
  spin θ h := (s.pearl θ (tuner_knobs h)).spin c h

theorem Strings.tune [ElemTheory] [IntegrationTheory]
    (h : Strings u b g) (c : Calibrated u) (hm : Loop.order ≤ s 280) :
    ∃ θ ∈ Glide.knobs, Price (s 288) θ ∧
      ∃ p, Sailed u (b θ) (g θ) p := by
  obtain ⟨θ,t⟩ := c.pick ((h.harp c).hearing c.sound) hm
  have i := tuner t.price
  have k := tuner_knobs i
  have m := h.pearl θ k
  have f := m.fly c i
  have w : slipstream l .bare ≤ s 283 := by simp only [slipstream,wet]; price []
  exact ⟨θ,k,t.price,_,f,m.ship,t.zones c.sound (f.ghost.mono w) (len_price _).low⟩

end

/-! ## Obtaining the inputs -/

omit [Ridge] [Loop] in
theorem knob_eval {θ} (h : θ ∈ Glide.knobs) :
    Shadows θ (0 : Test.XY) :=
  Shadows.zero.on_disc (disc_anti (by price [] : (0:ℝ) ≤ s 275) h)

section

variable [Gold]

theorem weld_gold {θ} (h : θ ∈ Glide.knobs) :
    Weld .main (Gold.g θ) (s 280) := by
  refine Adapted.mono ?_ (by price [] : (s 279 : ℝ) ≤ s 280)
  refine Gold.joint.comp_of_disc (f := Prod.mk θ)
    ((Adapted.const _).pair .id) (fun _ hz => ⟨h,hz⟩) ?_
  intro z _
  rw [disc_prod]
  exact fun _ hx => ⟨mem_disc_self,hx⟩

theorem basis_gold :
    Adapted (s 279) Glide.knobs (fun θ => (Gold.boost θ).basis (C .main)) := by
  refine .matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact Gold.boost_reg.entry 0 0
  · exact Gold.boost_reg.entry 0 1
  · exact .const 0
  · exact .const 0
  · exact Gold.boost_reg.entry 1 0
  · exact Gold.boost_reg.entry 1 1
  all_goals first | exact .const 0 | exact .const 1

theorem strings_gold [Gold.Dense] [TransferTheory] {u : Route .main}
    (c : Calibrated u) :
    Strings u Gold.boost Gold.g where
  pearl θ h := {
    ship := Gold.ship h
    weld := weld_gold h
    hess := Gold.hess h
    twist := Gold.twist h
    aff := by rw [edge,ite_eq_left rfl]; exact Gold.Dense.affine h
    close := fun _ => by rw [face,ite_eq_left rfl]; exact Gold.Dense.zero h
    sized := (Gold.ore h).sized
    fee := fun z hz => by
      rw [← c.pp_eq (knob_eval h) hz,feedGrade,ite_eq_left rfl]
      exact (Gold.ore h).pp (c.hull_box _ hz)
  }
  joint := by
    refine Adapted.mono ?_ (by price [] : (s 279 : ℝ) ≤ s 280)
    have b := basis_gold.comp_of_disc (U := Glide.knobs ×ˢ (C .main).box)
      (.fst .id) (fun _ hx => hx.1) (by
        intro x _; rw [disc_prod]; exact fun _ hx => hx.1)
    exact (b.transpose.mul Gold.joint).mul b

end

section
variable {i : Center}

theorem private_target [TransferTheory] {u : Route (.disk i)}
    (c : Calibrated u)
    {θ} (h : θ ∈ Glide.knobs)
    {z} (hz : z ∈ u.hull) :
    u.h.target ((θ,0),z) = ppModel (.disk i) 0 z := by
  rw [c.pp_eq .zero hz]
  have m := (target_cut c.big).models
  have k := cabin_aux c.big (cabin_entry (by price []) h)
  have j : ((θ,0),z) ∈ u.big.zone := ⟨k,hz⟩
  have j' : (((0,0) : AuxK),z) ∈ u.big.zone := ⟨aux_zero c.big,hz⟩
  refine (m j (((Reads.rep θ).pair .zero).pair (.rep z))).eq
    (m j' ((Reads.zero.pair .zero).pair (.rep z))) (.of_forall ?_)
  intro _
  change u.h.sheet (rep θ) (rep z) = u.h.sheet 0 (rep z)
  simp [Harbor.sheet,c.opened.potential,Loop.potential]

variable [DiskBase]

theorem weld_disk (i) : Weld (.disk i) (DiskBase.g i) (s 280) :=
  Adapted.mono (DiskBase.weld _) (by price [])

theorem strings_disk [TransferTheory] {u : Route (.disk i)}
    (c : Calibrated u) :
    Strings u (fun _ => DiskBase.boost i) (fun _ => DiskBase.g i) where
  pearl θ h := {
    ship := DiskBase.ship i
    weld := weld_disk i
    hess := DiskBase.hess i
    twist := DiskBase.twist i
    aff := by rw [edge,ite_eq_right (by simp)]; exact (DiskBase.ore i).affine
    close := fun _ => by rw [face,ite_eq_right (by simp)]; exact (DiskBase.ore i).zero
    sized := (DiskBase.ore i).sized
    fee := fun z hz => by
      rw [private_target c h hz,feedGrade,ite_eq_right (by simp)]
      exact (DiskBase.ore i).pp (c.hull_box _ hz)
  }
  joint := by
    refine (pp_ad _ (weld_disk i)).comp_of_disc (.snd .id) (fun _ hx => hx.2) ?_
    intro x _
    rw [disc_prod]
    exact fun _ hx => hx.2

end

/-! ## Main at adjusted metrics -/

section

variable {b : Boost K} {p p' : K} {g g' : MetricK}

theorem Sailed.move (t : Sailed u b g p)
    (h : Price (s 550) (p' - p)) :
    Sailed u b g p' :=
  {t with zones := t.zones.move (h.mono (by price []))}

variable [Belt.Geometry]

theorem adjustment {r : ℝ} (hr : s 550 ≤ r)
    (price : ∀ x ∈ (C l).area, Price r (g' x - g x))
    (c : Calibrated u) :
    Change u .bare r g' g where
  enough := le_trans (by simp only [toll,cost]; price []) hr
  price x hx := price x (c.slip.area hx)

variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory]

theorem Sailed.adjust [Gold] [AxK.Theory] {u : Route .main} {θ}
    (t : Sailed u (Gold.boost θ) (Gold.g θ) p)
    (c : Calibrated u)
    (a : Adjusted θ g') :
    Sailed u (Gold.boost θ) g' p := by
  have d := adjustment le_rfl (fun _ => a.delta) c
  have f := (t.change c d (wharf a.ship a.weld c)).book_bare c
  obtain ⟨f,z⟩ := t.carry f c d t.zones
  exact ⟨f,a.ship,z⟩

end

section
variable [Board.Theory]

def boat (u : Route l) (b : Boost K) (g : MetricK) (m : Motor.Mark K) :=
  (sail u b g).form u.P .bare m

def plank (u : Route .main) (b : Boost K) (p : K) (g : MetricK) :=
  (boat u b g ⟨p,p,0,0⟩).toSpine

variable {b : Boost K} {p : K} {g g' : MetricK}

theorem plank_mark (u : Route .main) (b) (p p' : K) (g) (R L) :
    (plank u b p g).mark p' R L = boat u b g ⟨p',p',R,L⟩ := by
  unfold plank boat Engine.form
  unfold Pattern.R Pattern.L
  simp only [ite_eq_left (show u.P.Main from rfl), ite_true]
  rfl

variable [Belt.Geometry] [ArcTheory] [TransferTheory] [GenericTheory] [Forecast] [Motor.Theory]

theorem Sailed.plank_compare {u : Route .main}
    (t : Sailed u b g p) (t' : Sailed u b g' p)
    (c : Calibrated u) (r : ℝ) (hr : s 550 ≤ r)
    (price : ∀ x ∈ (C .main).area, Price r (g x - g' x)) :
    Spine.Compare .main (plank u b p g) (plank u b p g') (r - s 408) := by
  let m : Motor.Mark K := ⟨p,p,0,0⟩
  exact (t'.compare t.toFlying c (adjustment hr price c)
    (m := m) (m' := m) t'.zones.amid t.zones.amid
    (v := r - s 408) (by price [hr]) (by simp only [toll,cost]; price [])).toCompare

theorem Sailed.plank_kit [FilterTheory] [IntegrationTheory] {u : Route .main}
    (t : Sailed u b g p)
    (c : Calibrated u) (q R L) (h : Price (s 550) (q-p))
    (right : Window u.δ R) (left : Window u.δ L) :
    Kit .main ((plank u b p g).mark q R L) := by
  rw [plank_mark]
  exact (t.ready c t.ship (m := ⟨q,q,R,L⟩) (fun _ => ⟨right,left⟩) rfl (t.move h).zones).kit

end
end

open ZoomCalc Ultra ZoomCalc.Cart Sailor
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

set_option genSizeOf false
set_option genInjectivity false

open Set Stage Motor

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Board.Theory]
variable {l : Lane}

omit [Forecast] [Ridge] [Loop] [Board.Theory] in
theorem naked_gap (l : Lane) : s 450 ≤ l.startWt / 1000 := by
  cases l <;> simp only [Lane.startWt] <;> price []

/-- All lane choices for carrying forward. -/
structure Rig (l : Lane) where
  u : Route l
  b : Boost K
  g : MetricK
  m : Motor.Mark K

def Rig.boat (r : Rig l) : Ann K := Skiff.boat r.u r.b r.g r.m

/-- Rig properties. -/
structure SetUp (r : Rig l) : Prop where
  cal : Calibrated r.u
  sailed : Sailed r.u r.b r.g r.m.p₀
  marks : Marks r.u r.m
  fixes : r.m.pdag = r.m.p₀
  right : |r.m.Rmark| ≤ 1
  left : |r.m.Lmark| ≤ 1

structure Launches (r : Rig l) (n : Naked) : Prop extends SetUp r where
  boat : n.ann = r.boat
  cert : Slope.Cert n.spine n.spot firstMenu (firstF l)
  high : High l.startWt (n.spot.pJ - n.ann.p₀)

/-- Guarantee on a naked annulus. -/
def Launch (l : Lane) (n : Naked) := ∃ r : Rig l, Launches r n

omit [Forecast] [Ridge] [Loop] [Board.Theory] in
theorem offset {c : ℝ} (p : 0 < c) (q : c < 0.01)
    {x : K} (h : Window c x) : |x| ≤ 1 := by
  have t : 0 < unitOff .base := mon_pos _
  have s := Shadows.real c
  rw [abs_of_pos ((mul_pos (half_pos (s.pos p)) t).trans_le h.1)]
  have u : unitOff .base ≤ 1 := by
    rw [← mon_zero]
    exact mon_strictAnti.antitone (by price [])
  exact h.2.trans ((mul_le_of_le_one_right (s.pos p).le u).trans
    (s.lt .one (q.trans (by norm_num))).le)

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
  [Belt.Geometry] [Motor.Theory] [Slope.Theory]

theorem set_up {r : Rig l} (a : SetUp r) :
    ∃ n, Naked.Good l n ∧ Launches r n := by
  have h := a.sailed.ready a.cal a.sailed.ship a.marks a.fixes a.sailed.zones
  obtain ⟨z,c,j,p⟩ := Slope.Theory.startup firstMenu l.startWt_pos (naked_gap l) h.slope h.rank
  exact ⟨⟨_,z,_⟩,⟨h.kit,h.pitch,j,p.price.mono (half_le_self l.startWt_pos.le)⟩,a,rfl,c,p⟩
end

class MainLaunch [Gold] [Tuned] [MainBase] [BareMain] : Prop where
  main : Launch .main BareMain.naked

class TuneLaunch [Gold] [Tuned] : Prop where
  after [MainBase] : ∃ m : BareMain, letI := m; MainLaunch

class DiskLaunch [DiskBase] [BareDisk] : Prop where
  disk (i) : Launch (.disk i) (BareDisk.naked i)

class Launched [Fleet] : Prop where
  launch (l : Lane) : Launch l (Fleet.naked l)

/-- Needed for tuning the main knobs. -/
class Cruise : Prop where
  permit : Loop.order ≤ s 280

/-! ## Main tuning -/

section
variable [Gold] [Gold.Dense]
variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
  [Belt.Geometry] [Motor.Theory] [Slope.Theory] [Cruise]
  [Ridge.Valid] [Loop.Layout] [Loop.Valid] [Sailor.Theory] [Anchor.Theory] [Rotor.Theory]
  [ElemTheory] [AxK.Theory]

theorem tune_launch : ∃ t : Tuned, letI := t; TuneLaunch := by
  obtain ⟨u,c⟩ := calibrate .main
  obtain ⟨θ,k,p,q,h⟩ := (strings_gold c).tune c Cruise.permit
  let b := Gold.boost θ
  let t : Tuned := {
    θ := θ
    ref := q
    c := u.δ
    run := plank u b q
    tuned := k
    θ_price := p
    c_pos := u.fits.pos
    c_small := u.fits.tiny
    center := fun _ => rfl
    gCart := fun _ => rfl
    boost := fun _ => rfl
    kit := fun a => (h.adjust c a).plank_kit c
    compare := fun a a' => (h.adjust c a).plank_compare (h.adjust c a') c
  }
  refine ⟨t,⟨?_⟩⟩
  intro _
  let r : Rig .main := ⟨u,b,MainBase.g,⟨MainBase.p₀,MainBase.p₀,MainBase.offR,MainBase.offL⟩⟩
  obtain ⟨n,g,L⟩ := set_up (r := r) {
    cal := c
    sailed := (h.adjust c MainBase.adjusted).move MainBase.center
    marks := fun _ => ⟨MainBase.right,MainBase.left⟩
    fixes := rfl
    right := offset Tuned.c_pos Tuned.c_small MainBase.right
    left := offset Tuned.c_pos Tuned.c_small MainBase.left
  }
  have e : n.ann = MainBase.ann :=
    L.boat.trans (plank_mark u b q _ _ _ _).symm
  let m : BareMain := ⟨n,g,e⟩
  exact ⟨m,⟨⟨r,L⟩⟩⟩

@[instance_reducible] def makeTuned : Tuned := tune_launch.choose

attribute [local instance] makeTuned in
theorem makeTuneLaunch : TuneLaunch := tune_launch.choose_spec

end

section
variable [Gold] [Tuned] [TuneLaunch] [MainBase]

@[instance_reducible] def makeBareMain : BareMain := TuneLaunch.after.choose

attribute [local instance] makeBareMain in
theorem makeMainLaunch : MainLaunch := TuneLaunch.after.choose_spec
end

/-! ## Private annuli -/

section
variable [DiskBase]
variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
  [Belt.Geometry] [Motor.Theory] [Slope.Theory] [Cruise]
  [Ridge.Valid] [Loop.Layout] [Loop.Valid] [Sailor.Theory] [Anchor.Theory] [Rotor.Theory]
  [ElemTheory] [AxK.Theory]

theorem disk_launch : ∃ d : BareDisk, letI := d; DiskLaunch := by
  have aux (i : Center) : ∃ n, Naked.Good (.disk i) n ∧
      n.ann.gCart = DiskBase.g i ∧ n.spine.boost = DiskBase.boost i ∧ Launch (.disk i) n := by
    obtain ⟨u,c⟩ := calibrate (.disk i)
    obtain ⟨_,_,_,q,h⟩ := (strings_disk c).tune c Cruise.permit
    let r : Rig (.disk i) := ⟨u,DiskBase.boost i,DiskBase.g i,⟨q,q,0,0⟩⟩
    have no : ¬ u.P.Main := by change Lane.disk i ≠ .main; simp
    have z : |(0 : K)| ≤ 1 := by norm_num
    obtain ⟨n,g,L⟩ := set_up (r := r) ⟨c,h,fun e => (no e).elim,rfl,z,z⟩
    refine ⟨n,g,?_,?_,r,L⟩
    · rw [L.boat]; rfl
    · unfold Naked.spine; rw [L.boat]; rfl
  choose n g a b t using aux
  let d : BareDisk := ⟨n,g,a,b⟩
  exact ⟨d,⟨t⟩⟩

@[instance_reducible] def makeBareDisk : BareDisk := disk_launch.choose

attribute [local instance] makeBareDisk in
theorem makeDiskLaunch : DiskLaunch := disk_launch.choose_spec
end

/-! ## All lanes -/

section
variable [Gold] [Tuned] [MainBase] [BareMain] [DiskBase] [BareDisk]

@[instance_reducible] def makeFleet : Fleet where
  naked
    | .main => BareMain.naked
    | .disk i => BareDisk.naked i
  good
    | .main => BareMain.good
    | .disk i => BareDisk.good i

omit [Board.Theory] in
attribute [local instance] makeFleet in
theorem fleet_true : Fleet.True :=
  ⟨fun _ => rfl,rfl⟩

theorem launch_fleet [Fleet] [Fleet.True] [MainLaunch] [DiskLaunch] : Launched where
  launch
    | .main => Fleet.True.main.symm ▸ MainLaunch.main
    | .disk i => (Fleet.True.disk i).symm ▸ DiskLaunch.disk i

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeTuned
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeTuneLaunch
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeBareMain
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeMainLaunch
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeBareDisk
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeDiskLaunch
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeFleet
  SmoothBranching.ADS.Ext.T.Glide.Skiff.fleet_true
  SmoothBranching.ADS.Ext.T.Glide.Skiff.launch_fleet

/-! ## Provisioning for finalization

Two bounds can now be fixed. One pads all our needed real regions
of the belt (for `FleetPadding` this gives the pad around the tubes).
One will be a constant as required by the annulus program, given a
budget for low tests. These make the `Cap`.
-/

open Filter Topology

omit [Forecast] [Board.Theory] in
theorem pad_ok {u : Route l} (c : Calibrated u) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), u.pad ⊆ Loop.inner l ε := by
  let S : Set (ℝ × Test.XY) := {x |
    1/4 + x.1 < ‖x.2‖ ∧ ‖x.2‖ < 2 - x.1 ∧
    (l = .main → Loop.xmin + x.1 < x.2 0 ∧ x.2 0 < Loop.xmax - x.1)}
  have o : IsOpen S := by
    by_cases h : l = .main
    · simp only [S,h,true_implies,ofPred_and]
      repeat' apply IsOpen.inter
      all_goals exact isOpen_lt (by fun_prop) (by fun_prop)
    · simp only [S,h,IsEmpty.forall_iff,and_true,ofPred_and]
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))
  have s : {0} ×ˢ u.pad ⊆ S := by
    rintro ⟨_,x⟩ ⟨rfl,h⟩
    simp only [S,mem_ofPred_eq,add_zero,sub_zero]
    exact c.opened.extent h
  obtain ⟨_,_,v,_,a,b,t⟩ :=
    generalized_tube_lemma isCompact_singleton c.opened.compact o s
  filter_upwards [v.mem_nhds (a rfl)] with ε h
  exact fun x hx => ⟨c.opened.extent hx,@t (ε,x) ⟨h,b hx⟩⟩

/-- Low bounds fixed for finalization. -/
structure Coal (r : Rig l) (H : ℝ) : Prop extends ShineOn r.u r.b H where
  shield : Shield H
  guard : Guard (yard l) (patch (.base l) r.u.h) r.g (H - 1)
  pitch : |r.m.p₀| < K.real H

omit [Forecast] [Board.Theory] in
theorem coal [TransferTheory] [FilterTheory] [GenericTheory] [AxK.Theory] [Belt.Geometry]
    {r : Rig l} (a : SetUp r) : ∃ H, Coal r H := by
  obtain ⟨Z,b,i,j⟩ := a.cal.sandwich
  have g := a.cal.slip.guard a.sailed.sym a.sailed.strength a.sailed.cartesian
    (cost_bank l .bare) i b j
  have g' := (tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id).eventually g
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [a.sailed.shine_on,shield,g',eventually_gt_atTop |r.u.h.p|]
    with H s d f t
  rw [← sub_eq_add_neg] at f
  exact ⟨s,d,f,a.sailed.zones.amid.abs.lt (.real _) t⟩

/-- Choices on a lane. -/
structure Post (l : Lane) where
  r : Rig l
  d : Program
  H : ℝ

variable [Fleet]

structure Prepared [Cap] (p : Post l) : Prop extends Launches p.r (Fleet.naked l) where
  works : Works p.r.u.P p.d
  coal : Coal p.r p.H
  pad : p.r.u.pad ⊆ Loop.inner l Cap.pad
  limit : p.d.limit p.H ≤ Cap.C

class Dock [Cap] : Prop where
  post (l : Lane) : ∃ p : Post l, Prepared p

section
variable [Launched] [Motor.Theory] [TransferTheory] [FilterTheory]
  [GenericTheory] [AxK.Theory] [Belt.Geometry]

theorem ready_dock : ∃ c : Cap, letI := c; Dock := by
  choose r a using Launched.launch
  choose d w using fun l => Motor.Theory.motor _ (a l).cal.valid
  choose H b using fun l => coal (a l).toSetUp
  have s := eventually_all.mpr (fun l => pad_ok (a l).cal)
  have t := eventually_all.mpr (fun l => eventually_ge_atTop ((d l).limit (H l)))
  obtain ⟨C,one,lim⟩ := ((eventually_ge_atTop 1).and t).exists
  obtain ⟨ε,pos,pad⟩ := (eventually_mem_nhdsWithin.and
    (s.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  let c : Cap := ⟨ε,pos,C,one⟩
  exact ⟨c,⟨fun l => ⟨⟨r l,d l,H l⟩,a l,w l,b l,pad l,lim l⟩⟩⟩

@[instance_reducible] def makeCap : Cap := ready_dock.choose

attribute [local instance] makeCap in
theorem makeDock : Dock := ready_dock.choose_spec
end

namespace Prepared
variable [Cap] {p : Post l}

section
variable [Zoom] (m : Magnitude)

theorem hull (a : Prepared p) : p.r.u.hull ⊆ Belt.inner ⟨m,l⟩ := by
  rintro _ ⟨x,h,s⟩
  exact ⟨x,a.pad h,s⟩

theorem patch_big (a : Prepared p) :
    patch ⟨m,l⟩ p.r.u.big ⊆ Belt.areaPad ⟨m,l⟩ :=
  patch_mono (a.hull m)

theorem patch_core (a : Prepared p) :
    patch ⟨m,l⟩ p.r.u.h ⊆ Belt.areaPad ⟨m,l⟩ :=
  patch_mono (a.cal.sub_hull.trans (a.hull m))

end
end Prepared

theorem fleet_padding [Cap] [Dock] [Belt.Geometry] [TransferTheory]
    [GenericTheory] [ArcTheory] [Motor.Theory] :
    FleetPadding where
  pad l := by
    obtain ⟨p,a⟩ := Dock.post l
    rw [Naked.spine,a.boat]
    exact (a.sailed.runs a.cal a.sailed.zones.amid).patch.trans (a.patch_core .base)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeCap
  SmoothBranching.ADS.Ext.T.Glide.Skiff.makeDock
  SmoothBranching.ADS.Ext.T.Glide.Skiff.fleet_padding

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Skiff
