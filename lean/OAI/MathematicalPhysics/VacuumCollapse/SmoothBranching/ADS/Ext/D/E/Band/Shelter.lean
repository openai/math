module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandCadence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Calendar of a step (D9)

There are chokes (at integer dates), and a suffix equipped also with
a scale measured *from* the station side in units of δ². We need to
be precise about how far we've secured the optics (ahead of where we
have used a choke) and where the other equations and estimates apply.
Here are the regions we use to compare solutions in a chamber. Their
thresholds have halo: we extend the data a little past these limits
to use global packet operations, and make estimates through the
haloed region by locality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place

/-! ## Depth edges -/

inductive Edge
  | day (t : ℝ)
  | near (s : ℝ)

namespace Edge

instance : LT Edge := ⟨fun
  | day t, day t' => t' < t
  | near s, near s' => s < s'
  | near _, day _ => True
  | day _, near _ => False⟩

end Edge

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Edge

def level (a : Atlas b) : Edge → K
  | day t => a.depth (K.real t)
  | near s => K.real s * b.δ^2

def Valid (b : Book) : Edge → Prop
  | day t => t < Rung.steps b.page + 2
  | near s => 0 < s

private def late (b : Book) (t : ℝ) := (Rung.steps b.page + 2 - t : ℝ)

variable {a : Atlas b} (ha : a.FieldOK) {e f : Edge}

private theorem Valid.late_pos {t : ℝ} (h : (day t).Valid b) : 0 < late b t :=
  sub_pos.mpr h

private theorem day_level (a : Atlas b) (t : ℝ) :
    (day t).level a = K.real (late b t) * (a.stretch * b.δ^2) := by
  rw [late, map_sub, map_add, map_natCast, map_ofNat]; rfl

private theorem δ_pos (b : Book) : 0 < b.δ^2 :=
  pow_pos (mon_pos _) _

omit [Request] [Design] [Forecast] in
private theorem posK {x : ℝ} (h : 0 < x) : 0 < K.real x :=
  map_zero K.real ▸ K.real_strictMono h

include ha

private theorem scale : 0 < a.stretch * b.δ^2 :=
  mul_pos ha.pos (δ_pos b)

theorem Valid.pos (h : e.Valid b) : 0 < e.level a := by
  cases e with
  | day _ => rw [day_level]; exact mul_pos (posK h.late_pos) (scale ha)
  | near _ => exact mul_pos (posK h) (δ_pos b)

/-- Separation in the calendar; won't even touch in the halo. -/
theorem separate (he : e.Valid b) (hf : f.Valid b) (l : e < f) :
    ¬ Fuzzy (f.level a) (e.level a) := by
  intro h
  cases e <;> cases f
  · rw [day_level, day_level] at h
    change (_:ℝ) < _ at l
    exact lt_irrefl _ (h.lt_coeff (scale ha) (sub_lt_sub_left l _))
  · exact l
  · rename_i s t
    have h₂ := h.two_mul (he.pos ha).le
    rw [day_level, level, ←mul_assoc, ←mul_assoc] at h₂
    apply not_lt_of_ge ((mul_le_mul_iff_of_pos_right (δ_pos b)).mp h₂)
    have h₃ := (khuge_iff ha.pos.le).mpr ha.long (2*s / late b t)
    rw [map_div₀, map_mul, map_ofNat] at h₃
    exact (div_lt_iff₀' (posK hf.late_pos)).mp h₃
  · exact lt_irrefl _ (h.lt_coeff (δ_pos b) l)

theorem Valid.price (h : e.Valid b) :
    ExactPrice (2*b.d) (e.level a) := by
  have δ : ExactPrice b.d b.δ := .mon _
  cases e with
  | near s =>
    change 0 < s at h
    unfold level
    simpa only [Nat.cast_ofNat, zero_add] using (ExactPrice.real h.ne').mul (δ.pow 2)
  | day t =>
    have hz : Low 0 a.stretch :=
      (Fuzzy.of_le ((khuge_iff ha.pos.le).mpr ha.long).one_lt.le).low zero_le_one ExactPrice.one.low
    have p : ExactPrice 0 a.stretch := ⟨ha.stretch, hz⟩
    rw [day_level]
    simpa only [Nat.cast_ofNat, zero_add] using
      (ExactPrice.real h.late_pos.ne').mul (p.mul (δ.pow 2))

end Edge

/-! ## Regions -/

abbrev floor (b : Book) := 1e-18 * b.dial.Ldiam
abbrev rear (b : Book) := 1e-21 * b.dial.Ldiam

variable (a : Atlas b)

/-- Region with vacuum and optical goals. -/
def zone (b : Book) : Set (KV 4) :=
  {x | Fuzzy (floor b) (b.ann.level x) ∧ Fuzzy (b.ann.level x) (2*b.dial.Hdiam) ∧
       b.dial.Admit b.ann 550 x}

/-- E side of the annulus. -/
def fund : Set (KV 4) :=
  {x | Fuzzy (floor b) (b.ann.level x) ∧ Fuzzy (b.ann.level x) (a.depth (-1)) ∧
       b.dial.Admit b.ann 550 x}

/-- Depth test for editing. -/
def edge (x : KV 4) : Prop :=
  Fuzzy (b.ann.level x) (a.depth (-0.4))

def aperture (t α : ℝ) : Set (KV 4) :=
  {x | Fuzzy (-(2*b.dial.Hdiam)) (b.ann.level x) ∧
    Fuzzy (b.ann.level x) (a.depth (K.real t)) ∧ b.dial.Admit b.ann (K.real α) x}

def jamb : Set (KV 4) := aperture a (-0.4) 640

def sleeve : Set (KV 4) :=
  {x | Fuzzy (rear b) (b.ann.level x) ∧ edge a x}

/-- Basic geometry needed for level and halo comparisons. -/
structure Shelter : Prop where
  field : a.FieldOK
  width : b.w = Book.fare b.yr
  regular : b.ann.Regular b.w

variable {a}

/-! ## Width budgets

In particular: geometric widths are very cheap even compared to the
aperture slack. Annular widths here (book widths by time of day)
have both time and spatial overhead small compared to d, and large
compared to aperture widths.
-/

abbrev apCost (b : Book) := b.f * Dial.room b.page

abbrev largeCost (b : Book) := Depth.W b.yr.x

section

variable (b)

theorem f_pos : 0 < b.f :=
  mul_pos b.yr.pos (Nat.cast_pos.mpr (zero_lt_one.trans b.page.one_lt_ratio))

theorem d_pos : 0 < b.d :=
  mul_pos (f_pos b) (db_pos _)

theorem ap_pos : 0 < apCost b :=
  b.yr.nextLadder.Δ_pos

theorem large_pos : 0 < largeCost b :=
  b.yr.nextLadder.W_pos

theorem blank_pos : 0 < b.blank := by
  eprice [b.yr.pos]

theorem fare_pos : 0 < Book.fare b.yr := by
  unfold Book.fare
  eprice [b.yr.pos]

theorem fee_order :
    1e12 * Book.fare b.yr ≤ apCost b ∧
    1e12 * apCost b ≤ b.blank ∧
    1e12 * b.blank ≤ b.band ∧
    1e12 * b.band ≤ largeCost b ∧
    1e12 * largeCost b ≤ b.tz ∧
    1e12 * b.tz ≤ b.d := by
  unfold Book.fare largeCost Depth.W
  eprice [b.yr.pos]

theorem ap_large : 10 * apCost b ≤ largeCost b := by
  obtain ⟨_, h, i, j, _⟩ := fee_order b
  linarith only [ap_pos b, h, i, j]

theorem large_d : 10 * largeCost b ≤ b.d := by
  obtain ⟨_, _, _, _, h, i⟩ := fee_order b
  linarith only [large_pos b, h, i]

end

namespace Shelter
variable (h : Shelter a)
include h

theorem w_pos : 0 < b.w :=
  h.width.symm ▸ fare_pos b

theorem w_ap : 1e12 * b.w ≤ apCost b :=
  h.width.symm ▸ (fee_order b).1

theorem w_d : 1e12 * b.w ≤ b.d :=
  h.w_ap.trans (by linarith only [ap_pos b, ap_large b, large_d b])

theorem w_large : 2 * b.w < largeCost b := by
  linarith only [h.w_ap, ap_large b, ap_pos b]

end Shelter

/-! ## Comparing depth thresholds -/

structure Mark (b : Book) (x : K) : Prop where
  pos : 0 < x
  cost : ExactPrice (2*b.d) x

structure Gap (b : Book) (x y : K) : Prop where
  left : Mark b x
  right : Mark b y
  separate : ¬ Fuzzy y x

namespace Gap
variable {x y z : K} (h : Gap b x y)
include h

theorem lt : x < y :=
  lt_of_not_ge fun g => h.separate (.of_le g)

theorem above (g : Fuzzy y z) : x < z :=
  lt_of_not_ge fun i => h.separate (g.trans_right i)

theorem below (g : Fuzzy z x) : z < y :=
  lt_of_not_ge fun i => h.separate (g.trans_left i)

theorem disjoint (a : Fuzzy y z) (s : Fuzzy z x) : False :=
  h.separate (a.trans s)

theorem trans (k : Gap b y z) : Gap b x z where
  left := h.left
  right := k.right
  separate g := h.separate (g.trans_left k.lt.le)

theorem cost : ExactPrice (2*b.d) (y - x) where
  price := h.right.cost.price.sub h.left.cost.price
  low r := h.separate ((Fuzzy.refl x).perturb h.left.cost.low r)

end Gap

section
variable (b)

theorem near_mark (s : ℝ) (hs : 0 < s) :
    Mark b (K.real s * b.δ^2) :=
  ⟨mul_pos (Edge.posK hs) (Edge.δ_pos b), by
    simpa only [zero_add] using! (ExactPrice.real hs.ne').mul b.yr.nextScale.Odiam⟩

theorem near_gap {s t : ℝ} (hs : 0 < s) (h : s < t) :
    Gap b (K.real s * b.δ^2) (K.real t * b.δ^2) :=
  ⟨near_mark b _ hs, near_mark b _ (hs.trans h), fun i =>
    lt_irrefl _ (i.lt_coeff (Edge.δ_pos b) h)⟩

omit [Request] [Design] [Forecast] in
theorem real_scientific (m : ℕ) (s : Bool) (e : ℕ) :
    K.real (OfScientific.ofScientific m s e) = OfScientific.ofScientific m s e := by
  rw [←Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific]

theorem floor_near :
    floor b = K.real 1e-32 * b.δ^2 := by
  show 1e-18 * (1e-14 * b.δ^2) = _
  rw [←mul_assoc, real_scientific]
  norm_num

theorem rear_near :
    rear b = K.real 1e-35 * b.δ^2 := by
  show 1e-21 * (1e-14 * b.δ^2) = _
  rw [←mul_assoc, real_scientific]
  norm_num

theorem rear_floor : Gap b (rear b) (floor b) := by
  rw [rear_near, floor_near]
  exact near_gap b (by norm_num) (by norm_num)

theorem rear_mark : Mark b (rear b) := (rear_floor b).left

theorem floor_mark : Mark b (floor b) := (rear_floor b).right

end

theorem Mark.earn {x : K} (h : Mark b x) :
    High (largeCost b) x :=
  h.cost.price.high (by linarith only [d_pos b, large_d b])

theorem Mark.le_H {x : K} (h : Mark b x) :
    x < b.dial.Hdiam := by
  have := h.earn.abs_lt b.yr.nextScale.Hdiam.low
  rw [abs_of_pos h.pos, abs_of_pos b.yr.nextScale.Hdiam_pos] at this
  exact this

namespace Shelter
variable (h : Shelter a)
include h

theorem mark {e : Edge} (he : e.Valid b) : Mark b (e.level a) :=
  ⟨he.pos h.field, he.price h.field⟩

theorem gap {e f : Edge} (he : e.Valid b) (hf : f.Valid b) (hef : e < f) :
    Gap b (e.level a) (f.level a) :=
  ⟨h.mark he, h.mark hf, Edge.separate h.field he hf hef⟩

theorem day_gap {t t' : ℝ} (ht : t < Rung.steps b.page + 2) (l : t' < t) :
    Gap b (a.depth (K.real t)) (a.depth (K.real t')) :=
  h.gap (e := .day t) (f := .day t') ht (l.trans ht) l

theorem near_day {t s : ℝ} (hs : 0 < s) (ht : t < Rung.steps b.page + 2) :
    Gap b (K.real s * b.δ^2) (a.depth (K.real t)) :=
  h.gap (e := .near s) (f := .day t) hs ht trivial

theorem floor_day {t : ℝ} (ht : t < Rung.steps b.page + 2) :
    Gap b (floor b) (a.depth (K.real t)) := by
  rw [floor_near]
  exact h.near_day (by norm_num) ht

omit h in
private theorem time : (-0.4 : ℝ) < Rung.steps b.page + 2 :=
  lt_trans (by norm_num : (-0.4 : ℝ) < 0) (by positivity)

theorem floor_edge : Gap b (floor b) (a.depth (-0.4)) := by
  simpa only [map_neg, real_scientific] using h.floor_day time

theorem edge_fund : Gap b (a.depth (-0.4)) (a.depth (-1)) := by
  simpa only [map_neg, real_scientific, map_one] using h.day_gap (t' := -1) time (by norm_num)

theorem floor_fund : Gap b (floor b) (a.depth (-1)) :=
  h.floor_edge.trans h.edge_fund

theorem rear_edge : Gap b (rear b) (a.depth (-0.4)) :=
  (rear_floor b).trans h.floor_edge

end Shelter

/-! ## Day tests -/

def dayMax (b : Book) : ℝ := Rung.steps b.page + 2

def date (a : Atlas b) (x : K) := a.toFieldData.day b x

namespace Shelter
variable (h : Shelter a)
include h

theorem date_depth (t : K) : date a (a.depth t) = t := by
  rw [date, FieldData.day, Atlas.depth, FieldData.depth, mul_div_cancel_right₀ _ (Edge.scale h.field).ne']
  abel

theorem depth_date (x : K) : a.depth (date a x) = x := by
  rw [date, FieldData.day, Atlas.depth, FieldData.depth, sub_sub_cancel,
    div_mul_cancel₀ _ (Edge.scale h.field).ne']

theorem date_anti : StrictAnti (date a) :=
  fun _ _ l => sub_lt_sub_left (div_lt_div_of_pos_right l (Edge.scale h.field)) _

theorem depth_anti : StrictAnti a.depth :=
  fun _ _ l => mul_lt_mul_of_pos_right (sub_lt_sub_left l _) (Edge.scale h.field)

omit h in
private theorem depth_eq (a : Atlas b) (t : ℝ) :
    a.depth (K.real t) = K.real (dayMax b - t) * (a.stretch * b.δ^2) :=
  Edge.day_level a t

theorem after (t : ℝ) (ht : t < dayMax b) (x : K) :
    Fuzzy x (a.depth (K.real t)) ↔ ∀ s : ℝ, s < t → K.real s < date a x := by
  constructor
  · exact fun hx s hs => by
      rw [←h.date_depth (K.real s)]
      exact h.date_anti ((h.day_gap ht hs).below hx)
  intro l

  rw [depth_eq, Fuzzy.upper (Edge.scale h.field).le (sub_pos.mpr ht).ne']
  intro ε he
  rw [show dayMax b - t + ε = dayMax b - (t-ε) by abel, ←depth_eq]
  have k := h.depth_anti (l (t - ε) (sub_lt_self _ he))
  rw [h.depth_date] at k
  exact k.le

theorem before (t : ℝ) (ht : t < dayMax b) (x : K) :
    Fuzzy (a.depth (K.real t)) x ↔ ∀ s : ℝ, t < s → date a x < K.real s := by
  rw [depth_eq]
  constructor
  · intro hx s hs
    have k := hx.coeff_lt (Edge.scale h.field) (sub_lt_sub_left hs (dayMax b))
    rw [←depth_eq] at k
    rw [←h.date_depth (K.real s)]
    exact h.date_anti k
  intro l
  rw [Fuzzy.lower (Edge.scale h.field).le (sub_pos.mpr ht).ne']
  intro ε he
  rw [sub_sub, ←depth_eq]
  have k := h.depth_anti (l (t + ε) (lt_add_of_pos_right _ he))
  rw [h.depth_date] at k
  exact k.le

end Shelter

/-! ## Tests in the chamber -/

namespace Shelter

variable (h : Shelter a) {x y : K} {X Y p : KV 4}

omit [Request] [Design] [Forecast] in
private theorem low {w : ℝ} (s : Pos w x) : Low w x := by
  simpa only [neg_neg, inv_inv] using s.inv.inv (inv_ne_zero s.pos.ne')

include h

theorem quiet (hx : High (2*b.w) x) :
    |x| ≤ b.ann.a * b.ann.quiet / 2 := by
  have n : Low (2*b.w) (b.ann.a * b.ann.quiet / 2) := by
    rw [two_mul]
    simpa only [sub_zero] using ((low h.regular.a).mul (low h.regular.quiet)).div
      (Price.ofNat 2) (by norm_num)
  have k := (hx.abs_lt n).le
  rwa [abs_of_pos (half_pos (mul_pos h.regular.a.pos h.regular.quiet.pos))] at k

theorem tube (hX : Price (largeCost b) (b.ann.level X)) :
    X ∈ b.ann.tube :=
  Door.tube h.regular (h.quiet (hX.high h.w_large))

theorem pocket (hp : Price (largeCost b) (p 2)) : p ∈ b.ann.pocketBand :=
  Door.band h.regular (h.quiet (hp.high h.w_large))

theorem chart_level (hp : Price (largeCost b) (p 2)) :
    b.ann.level (b.ann.pocketChart p) = p 2 :=
  Door.level_chart h.regular (h.pocket hp)

/-! Chamber widths. We only spend Cartesian disc radius at price
2d plus the geometric budget. -/

abbrev radius (b : Book) := 2 * b.d + b.w

theorem radius_bound : radius b ≤ 2.01*b.d := by
  unfold radius
  linarith only [h.w_pos, h.w_d]

theorem upper_width (m : Low (2*b.d) x) (hx : Fuzzy (b.ann.level X) x)
    (s : Y ∈ disc (radius b) X) : Fuzzy (b.ann.level Y) x :=
  hx.perturb m (Door.high_level h.regular s)

theorem lower_width (m : Low (2*b.d) x) (hx : Fuzzy x (b.ann.level X))
    (s : Y ∈ disc (radius b) X) : Fuzzy x (b.ann.level Y) :=
  hx.perturb_right m (Door.high_level h.regular s)

theorem admit_width (p : Price (largeCost b) (b.ann.level X))
    (hx : b.dial.Admit b.ann x X) (s : Y ∈ disc (largeCost b + b.w) X) :
    b.dial.Admit b.ann x Y := by
  have y := Door.high_level h.regular s
  have m := b.yr.nextScale
  have l : apCost b ≤ largeCost b := by linarith only [ap_pos b, ap_large b]
  apply hx.perturb h.regular (large_pos b).le m.Δ_pos.le (m.Δ.low.mono l) s
  exact h.tube (by simpa using y.price.add p)

theorem admit_of_near (p : Price (largeCost b) (b.ann.level X))
    (hx : b.dial.Admit b.ann x X) (s : Y ∈ disc (radius b) X) :
    b.dial.Admit b.ann x Y :=
  h.admit_width p hx (disc_anti (add_le_add_left
    (by linarith only [large_d b, large_pos b]) _) s)

theorem edge_width (hx : edge a X) (s : Y ∈ disc (radius b) X) : edge a Y :=
  h.upper_width h.edge_fund.left.cost.low hx s

theorem sleeve_width (hx : X ∈ sleeve a) :
    disc (radius b) X ⊆ sleeve a :=
  fun _ s => ⟨h.lower_width (rear_mark b).cost.low hx.1 s, h.edge_width hx.2 s⟩

end Shelter

theorem span {x y z : K} (mx : Mark b x) (mz : Mark b z) (xy : Fuzzy x y) (yz : Fuzzy y z) :
    Mark b y where
  pos := xy.pos mx.pos
  cost := ⟨yz.price (xy.pos mx.pos).le mz.cost.price, xy.low mx.pos.le mx.cost.low⟩

theorem twice_H (b : Book) : ExactPrice (largeCost b) (2*b.dial.Hdiam) := by
  simpa only [map_ofNat, zero_add] using! (ExactPrice.real
    (show (2:ℝ) ≠ 0 by norm_num)).mul b.yr.nextScale.Hdiam

theorem zone_bounds {X : KV 4} (hx : X ∈ zone b) :
    0 < b.ann.level X ∧ Price (largeCost b) (b.ann.level X) ∧ Low (2*b.d) (b.ann.level X) :=
  have pos := hx.1.pos (floor_mark b).pos
  ⟨pos, hx.2.1.price pos.le (twice_H b).price,
    hx.1.low (floor_mark b).pos.le (floor_mark b).cost.low⟩

namespace Shelter

variable (h : Shelter a) {X : KV 4}
include h

theorem zone_tube (hx : X ∈ zone b) : X ∈ b.ann.tube :=
  h.tube (zone_bounds hx).2.1

theorem sleeve_mark (hx : X ∈ sleeve a) : Mark b (b.ann.level X) :=
  span (rear_mark b) h.rear_edge.right hx.1 hx.2

theorem fund_mark (hx : X ∈ fund a) : Mark b (b.ann.level X) :=
  span (floor_mark b) h.edge_fund.right hx.1 hx.2.1

theorem fund_zone : fund a ⊆ zone b :=
  fun _ hx => ⟨hx.1, hx.2.1.trans_right
    (h.edge_fund.right.le_H.le.trans (by
      rw [two_mul]; exact le_add_of_nonneg_right b.yr.nextScale.Hdiam_pos.le)), hx.2.2⟩

theorem zone_width (hx : X ∈ zone b) : disc (radius b) X ⊆ zone b :=
  fun _ s => ⟨h.lower_width (floor_mark b).cost.low hx.1 s,
    h.upper_width ((twice_H b).low.mono (by linarith only [large_d b, d_pos b])) hx.2.1 s,
    h.admit_of_near (zone_bounds hx).2.1 hx.2.2 s⟩

theorem fund_width (hx : X ∈ fund a) : disc (radius b) X ⊆ fund a :=
  fun _ s => ⟨h.lower_width (floor_mark b).cost.low hx.1 s,
    h.upper_width h.edge_fund.right.cost.low hx.2.1 s,
    h.admit_of_near (h.fund_mark hx).earn.price hx.2.2 s⟩

end Shelter

/-! ## Shutter -/

omit [Request] [Design] [Forecast] in
theorem low_fuzzy {x y : K} {s : ℝ} (hx : 0 ≤ x) (hs : s ≠ 0) :
    max (K.real s * x - y) 0 ≺ₖ₀ x ↔ Fuzzy (K.real s * x) y := by
  rw [Fuzzy.lower hx hs, klittle_base_iff,
    abs_of_nonneg (le_max_right _ _), abs_of_nonneg hx]
  apply forall_congr' fun r => forall_congr' fun hr => ?_
  rw [map_sub, sub_mul, max_le_iff, and_iff_left (mul_nonneg (Edge.posK hr).le hx)]
  exact sub_le_comm

theorem shutter_iff {p : KV 4} :
    b.Shutter p ↔ Fuzzy (1e-20*b.dial.Ldiam) (p 2) ∧ Price (2*b.d) (p 2) ∧
      b.dial.Ap b.ann 600 (p 3) := by
  have k : max (1e-20*b.dial.Ldiam - p 2) 0 ≺ₖ₀ b.dial.Ldiam ↔
      Fuzzy (1e-20*b.dial.Ldiam) (p 2) := by
    rw [←real_scientific]
    exact low_fuzzy b.yr.nextScale.Ldiam_pos.le (by norm_num)
  exact ⟨fun s => ⟨k.mp s.floor, s.depth, s.ap⟩,
    fun ⟨g,e,a⟩ => ⟨a,e,k.mpr g⟩⟩

theorem small_cost (b : Book) : largeCost b ≤ 2*b.d := by
  linarith only [large_d b, d_pos b]

theorem ap_move {y z r : K} (h : Price (0.8*b.d) (z-y)) :
    b.dial.Ap b.ann r y ↔ b.dial.Ap b.ann r z := by
  have h' : High (apCost b) (z-y) :=
    h.high (by linarith only [d_pos b, ap_large b, large_d b])
  have m := b.yr.nextScale
  exact ⟨fun s => s.perturb m.Δ_pos.le m.Δ.low h',
    fun s => s.perturb m.Δ_pos.le m.Δ.low h'.sub_symm⟩

abbrev shutter_floor (b : Book) := 1e-20*b.dial.Ldiam

theorem shutter_gap (b : Book) : Gap b (shutter_floor b) (floor b) := by
  rw [floor_near]
  have : shutter_floor b = K.real 1e-34 * b.δ^2 := by
    rw [real_scientific, shutter_floor, Dial.Ldiam, ←mul_assoc]
    norm_num
  rw [this]
  exact near_gap b (by norm_num) (by norm_num)

theorem shutter_mark {p : KV 4} (s : b.Shutter p) : Mark b (p 2) :=
  let m := (shutter_gap b).left
  let l := (shutter_iff.mp s).1
  ⟨l.pos m.pos, s.depth, l.low m.pos.le m.cost.low⟩

namespace Shelter
variable (h : Shelter a) {X Y p : KV 4}
include h

theorem shutter_pocket (s : b.Shutter p) : p ∈ b.ann.pocketBand :=
  h.pocket (s.depth.mono (small_cost b))

theorem shutter_level (s : b.Shutter p) :
    b.ann.level (b.ann.pocketChart p) = p 2 :=
  Door.level_chart h.regular (h.shutter_pocket s)

theorem shutter_admit_iff (s : b.Shutter p) (r : K) :
    b.dial.Admit b.ann r (b.ann.pocketChart p) ↔ b.dial.Ap b.ann r (p 3) :=
  Dial.admit_pocket h.regular (h.shutter_pocket s)

theorem admit_shutter (s : b.dial.Admit b.ann 600 X)
    (lo : Fuzzy (shutter_floor b) (b.ann.level X))
    (hi : Price (2*b.d) (b.ann.level X)) :
    ∃ p, b.Shutter p ∧ b.ann.pocketChart p = X := by
  obtain ⟨p,hp,rfl⟩ := Door.exists_pocket h.regular (s.tube h.regular)
  rw [Door.level_chart h.regular hp] at lo hi
  exact ⟨p, shutter_iff.mpr ⟨lo,hi,(Dial.admit_pocket h.regular hp).mp s⟩, rfl⟩

theorem shutter_set
    (g : ∃ p q, b.Shutter p ∧ b.Shutter q ∧ b.ann.pocketChart p = X ∧
      b.ann.pocketChart q = Y ∧ Price (0.8*b.d) (q - p) ∧ Fuzzy (p 2) (q 2)) :
    Fuzzy (b.ann.level X) (b.ann.level Y) ∧
    (∀ r, b.dial.Admit b.ann r X ↔ b.dial.Admit b.ann r Y) ∧
    Mark b (b.ann.level X) ∧ Mark b (b.ann.level Y) := by
  obtain ⟨p,q,s,t,rfl,rfl,pr,l⟩ := g
  rw [h.shutter_level s, h.shutter_level t]
  exact ⟨l, fun r => (h.shutter_admit_iff s r).trans
    ((ap_move (pr 3)).trans (h.shutter_admit_iff t r).symm), shutter_mark s, shutter_mark t⟩

/-! ## Editing aperture widths (truncated to the geometry tube) -/

theorem aperture_price {t α : ℝ} (ht : t < dayMax b)
    (hx : X ∈ aperture a t α) :
    Price (largeCost b) (b.ann.level X) := by
  rcases le_total 0 (b.ann.level X) with i|i
  · exact hx.2.1.price i (h.floor_day ht).right.earn.price
  · simpa only [neg_neg] using (hx.1.neg.price (neg_nonneg.mpr i) (twice_H b).neg.neg.price).neg

theorem aperture_width {t α : ℝ} (ht : t < dayMax b)
    (hx : X ∈ aperture a t α) :
    disc (radius b) X ⊆ aperture a t α :=
  fun _ s => ⟨h.lower_width ((twice_H b).neg.low.mono (small_cost b)) hx.1 s,
    h.upper_width (h.floor_day ht).right.cost.low hx.2.1 s,
    h.admit_of_near (h.aperture_price ht hx) hx.2.2 s⟩

theorem jamb_price (hx : X ∈ jamb a) : Price (largeCost b) (b.ann.level X) :=
  h.aperture_price time hx

theorem jamb_width (hx : X ∈ jamb a) : disc (radius b) X ⊆ jamb a :=
  h.aperture_width time hx

end Shelter

theorem mem_jamb {X : KV 4} :
    X ∈ jamb a ↔ Fuzzy (-(2*b.dial.Hdiam)) (b.ann.level X) ∧
      edge a X ∧ b.dial.Admit b.ann 640 X := by
  simp only [jamb, aperture, Set.mem_ofPred_eq, map_neg, map_ofNat, real_scientific, edge]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
