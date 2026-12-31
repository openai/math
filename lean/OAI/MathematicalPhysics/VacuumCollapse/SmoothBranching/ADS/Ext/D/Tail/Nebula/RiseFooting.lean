module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Dynasty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Doors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Geometry of the renewal chamber

The renewal window of `Dynasty` is embedded in a larger buffer for
annular width tests, motion of rays etc. Both have room in depth and
angle with a strict width, even for the aperture condition involving
the *next* year.

* `price_tail`: tactic for price comparisons.
* `footing` budget, `Ready`: assuming annular regularity.
* `basin`, `wake`: enlarged corridor and angular region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Doors XPay

open Ultra ZoomCalc Stage Stage.Scenario Silo Campaign Campaign.Smear
variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar

local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

theorem cutY : (y).Cut := Calendar.cut Calendar.today
theorem cutZ : (z).Cut := Calendar.cut (Calendar.run (by decide))
theorem step : (y).SendsTo z := Calendar.sendsTo Calendar.today

theorem stepYear : (z).year.x = (y).f := step.x

theorem page : (y).page.Next (z).page := cutZ.page

section
omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Script]
  [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem pow31 : ((10 : ℝ)^32)^(31 : Year.Rank).val = 10^992 := by
  rw [←pow_mul]
  rfl

theorem pow2 : ((10 : ℝ)^32)^(2 : Year.Rank).val = 10^64 := by
  rw [←pow_mul]
  rfl

theorem pow0 : ((10 : ℝ)^32)^(0 : Year.Rank).val = 10^0 := by
  rw [←pow_mul]
  rfl

theorem pow4 : ((10 : ℝ)^32)^(4 : Year.Rank).val = 10^128 := by
  rw [←pow_mul]
  rfl

end

theorem costs : (z).dialPrices = (y).nextDialPrices :=
  (y).dialPrices_step z step.age_ne_zero step.page step.old step.x

theorem dial_step : (z).dial = (y).nextDial :=
  congrArg Dial.atPrices costs

theorem W_fee : (z).dialPrices.W = 2 * ((y).x * c 63) := by
  rw [costs]
  rfl

theorem ay : (y).dialPrices.a = (y).x * 10 := rfl
theorem χy : (y).dialPrices.χ = (y).x * Dial.buffer (y).oldPage := rfl
theorem Δy : (y).dialPrices.Δ = (y).x * Dial.room (y).oldPage := rfl
theorem az : (z).dialPrices.a = (z).x * 10 := rfl
theorem χz : (z).dialPrices.χ = (z).x * Dial.buffer (z).oldPage := rfl
theorem Δz : (z).dialPrices.Δ = (z).x * Dial.room (z).oldPage := rfl

/-- More than enough to absorb all the quiet geometry. -/
abbrev footing : ℝ := (y).x / ((y).page.v 245 : ℝ)^90

section
variable [Aperture] [Vista]

def Ready : Prop := hall.ann.Regular footing

/-- Bigger depth window. -/
def basin : Window := { window with u := 80 * (y).dial.a }

/-- Bigger test region, same angular wake. -/
def wake : Set K4 :=
  {x | x ∈ basin.zone ∧ ¬ (y).dial.Admit hall.ann 185 x}
end

/-- Menu comparisons in the annular renewal: accommodates `sweep`,
`window`, `basin` fields (in goal after unfolding), calendar ratio
and ranks 31,2,0,4. Otherwise `xpay`. -/
scoped macro &"price_tail" " [" hk:term,* "]" : tactic => `(tactic|
  (dsimp (config := {failIfUnchanged := false}) only [sweep, basin, window, margin]
   xpay ((Calendar.slip 0).pos)
     [step.x, stepYear, step.page, page, cutY.page,
      pow31, pow2, pow0, pow4, W_fee, ay, χy, Δy, az, χz, Δz, $hk,*]))

theorem lengths :
    0 < (z).dial.W ∧
    1e40 * (z).dial.W ≤ (z).dial.Hdiam ∧
    1e40 * (z).dial.Hdiam ≤ (y).dial.a :=
  ⟨(z).scale.W_pos, (z).W_Hdiam, by rw [dial_step]; exact (y).next_Hdiam_a⟩

theorem footing_pos : 0 < footing := by price_tail []

theorem sep : 10^40 * (z).dial.Δ ≤ (y).dial.Δ := by
  have gap : (y).dialPrices.Δ < (z).dialPrices.Δ := by price_tail []
  ezprice +sign [(z).scale.Δ, (y).scale.Δ, (y).scale.Δ_pos, gap]

variable [Aperture] [Vista]

theorem du_pos : 0 < window.du := by price_tail []

theorem d_pos {d} (hd : d ∈ window.range) : 0 < d := du_pos.trans_le hd.1

/-- Price tactic hint for arbitrary depth valuation. -/
theorem rates {d} (hd : d ∈ window.range) :
    (y).dialPrices.a ≤ d ∧ d ≤ (z).dialPrices.W := hd

theorem my_fee {d} (hd : d ∈ window.range) :
    window.mt d + 1e-3 * d ≤ window.my d := by
  change 0.715 * d + _ ≤ 0.727 * d
  linarith only [d_pos hd]

namespace Ready

variable (r : Ready)
include r

theorem ann : hall.ann.Regular footing := r

theorem weather : Scope.Weather hall.ann y :=
  ⟨(y).refined (.inr cutY.rate), r.ann.mono (by price_tail [])⟩

theorem next_weather : Scope.Weather hall.ann z :=
  ⟨(z).refined (.inr cutZ.rate), r.ann.mono (by price_tail [])⟩

theorem good : window.Good where
  fee_pos := by price_tail []
  regular := r.ann.mono (by price_tail [])
  pos := by
    change 0 < 0.16e-6 * (z).dial.W
    doors [lengths]
  order := by
    change 0.16e-6 * (z).dial.W ≤ 9 * (y).dial.a
    doors [lengths]
  price_l := by
    change ExactPrice (z).dialPrices.W (0.16e-6 * (z).dial.W)
    ezprice [(z).scale.W]
  price_u := by
    change ExactPrice (y).dialPrices.a (9 * (y).dial.a)
    ezprice [(y).scale.a]
  mv := by price_tail []
  mono_t := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by positivity)
  mono_x := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by positivity)
  mono_y := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by positivity)
  chain d hd := by
    have lo : 10000000 * window.fee < d := by price_tail [rates hd]
    have hi : 3 * d ≤ window.width := by price_tail [rates hd]
    dsimp only [window] at lo hi ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [lo, hi, d_pos hd]

theorem larger : basin.Good :=
  { r.good with
    order := by
      change 0.16e-6 * (z).dial.W ≤ 80 * (y).dial.a
      doors [lengths]
    price_u := by
      change ExactPrice (y).dialPrices.a (80 * (y).dial.a)
      ezprice [(y).scale.a] }

theorem quiet_gap :
    1e40 * (y).dial.a ≤ hall.ann.a * hall.ann.quiet / 2 := by
  have h : 2 * footing < (y).dialPrices.a := by price_tail []
  ezprice +sign [(y).scale.a, r.ann.a.inv, r.ann.quiet.inv, r.ann.a.pos, r.ann.quiet.pos, h]

theorem band {p} (hp : |p 2| ≤ 1e40 * (y).dial.a) :
    p ∈ hall.ann.pocketBand := Door.band r.ann (hp.trans r.quiet_gap)

theorem chart {p} (hp : p ∈ hall.ann.pocketBand) :
    hall.level (hall.ann.pocketChart p) = p 2 := Door.level_chart r.ann hp

theorem time (s x) : hall.level (AxK.shiftT s x) = hall.level x :=
  congrArg hall.ann.x (r.ann.pitch_time ..)

theorem rot (s x) : hall.level (AxK.rot s x) = hall.level x :=
  congrArg hall.ann.x (r.ann.pitch_rot ..)

end Ready

variable {x : K4}

theorem zone : x ∈ window.zone ↔
    Fuzzy (0.16e-6 * (z).dial.W) (hall.level x) ∧
    Fuzzy (hall.level x) (9 * (y).dial.a) := Iff.rfl

theorem region : x ∈ basin.zone ↔
    Fuzzy (0.16e-6 * (z).dial.W) (hall.level x) ∧
    Fuzzy (hall.level x) (80 * (y).dial.a) := Iff.rfl

theorem bigger : window.zone ⊆ basin.zone := by
  intro x hx
  apply region.mpr
  doors [zone.mp hx, lengths]

theorem reaches : bronze ⊆ wake := fun _ hx => ⟨bigger hx.1, hx.2⟩

theorem bounds (hx : x ∈ basin.zone) :
    0 < hall.level x ∧
    0.155e-6 * (z).dial.W ≤ hall.level x ∧ hall.level x ≤ 81 * (y).dial.a := by
  doors [region.mp hx, lengths]

theorem Ready.tube (r : Ready) (hx : x ∈ basin.zone) : x ∈ hall.ann.tube :=
  Door.tube r.ann <| show |hall.level x| ≤ _ from
    (abs_of_pos (bounds hx).1).le.trans (by doors [bounds hx, lengths, r.quiet_gap])

theorem depth {d} (hx : x ∈ basin.zone) (hd : ExactPrice d (hall.level x)) :
    d ∈ window.range := by
  obtain ⟨a, b⟩ := region.mp hx
  constructor
  · exact (b.price (bounds hx).1.le (by change Price (y).dialPrices.a _; ezprice [(y).scale.a])).le hd.low
  · exact hd.price.le (a.low (by doors [lengths]) (by change Low (z).dialPrices.W _; ezprice [(z).scale.W]))

/-- Same chamber membership tests. -/
structure Together (x x' : K4) : Prop where
  rises : Fuzzy (hall.level x) (hall.level x')
  falls : Fuzzy (hall.level x') (hall.level x)
  outside {k} : ¬ (y).dial.Admit hall.ann k x → ¬ (y).dial.Admit hall.ann k x'
  outside' {k} : ¬ (z).dial.Admit hall.ann k x → ¬ (z).dial.Admit hall.ann k x'

variable {x' : K4}

namespace Together
variable (h : Together x x')
include h

theorem smaller (hx : x ∈ window.zone) : x' ∈ window.zone :=
  ⟨Fuzzy.trans hx.1 h.rises, h.falls.trans hx.2⟩

theorem larger (hx : x ∈ basin.zone) : x' ∈ basin.zone :=
  ⟨Fuzzy.trans hx.1 h.rises, h.falls.trans hx.2⟩

theorem bronze (hx : x ∈ bronze) : x' ∈ bronze :=
  ⟨h.smaller hx.1, h.outside hx.2⟩

theorem gold (hx : x ∈ gold) : x' ∈ gold :=
  ⟨h.bronze hx.1, hx.2.imp (·.trans h.rises) h.outside'⟩

theorem wake (hx : x ∈ wake) : x' ∈ wake :=
  ⟨h.larger hx.1, h.outside hx.2⟩

end Together

namespace Ready

variable (r : Ready)
include r

theorem shift (s t x) : Together x (AxK.shiftT s (AxK.rot t x)) :=
  ⟨by rw [r.time, r.rot]; exact .refl _, by rw [r.time, r.rot]; exact .refl _,
   fun h h' => h ((Dial.admit_shift r.ann ..).mp h'),
   fun h h' => h ((Dial.admit_shift r.ann ..).mp h')⟩

theorem width (hx : x ∈ basin.zone) (hx' : x' ∈ disc (Scope.width y) x) : Together x x' :=
  have hl : High basin.dl (hall.level x' - hall.level x) :=
    Door.high_level r.ann (High.mono hx' (by price_tail []))
  have hk : Low basin.dl (hall.level x) :=
    Fuzzy.low hx.1 r.larger.pos.le r.larger.price_l.low
  have small : High (Scope.width y) (x - x') := by rw [←neg_sub]; exact High.neg hx'
  ⟨(Fuzzy.refl _).perturb_right hk hl,
   (Fuzzy.refl _).perturb hk hl,
   fun h h' => h (r.weather.admit_perturb r.weather.width_fee' h' (r.tube hx) small),
   fun h h' => h (r.next_weather.admit_perturb (by price_tail []) h' (r.tube hx) small)⟩

theorem bronze_room : Scope.Room (Scope.width y) bronze :=
  fun _ hx _ hx' => (r.width (bigger hx.1) hx').bronze hx

theorem gold_room : Scope.Room (Scope.width y) gold :=
  fun _ hx _ hx' => (r.width (bigger hx.1.1) hx').gold hx

theorem wake_room : Scope.Room (Scope.width y) wake :=
  fun _ hx _ hx' => (r.width hx.1 hx').wake hx

end Ready

/-! ## Variations in a pocket test -/

variable {d : ℝ} {p q : K4}

/-- Even `window.fee` suffices to stay off both apertures. -/
theorem ap_stable {t a b} (h : High window.fee (a - b)) :
    ((y).dial.Ap hall.ann t b → (y).dial.Ap hall.ann t a) ∧
    ((z).dial.Ap hall.ann t b → (z).dial.Ap hall.ann t a) :=
  ⟨fun k => k.perturb (y).scale.Δ_pos.le (y).scale.Δ.low (h.mono (by price_tail [])),
   fun k => k.perturb (z).scale.Δ_pos.le (z).scale.Δ.low (h.mono (by price_tail []))⟩

/-- Center of an angular or radial width test. -/
structure Test (p : K4) (d : ℝ) : Prop where
  ready : Ready
  band : p ∈ hall.ann.pocketBand
  site : hall.ann.pocketChart p ∈ basin.zone
  exact : ExactPrice d (p 2)

namespace Test

variable (h : Test p d)
include h

theorem level : hall.level (hall.ann.pocketChart p) = p 2 := h.ready.chart h.band

theorem range : d ∈ window.range := depth h.site (h.level.symm ▸ h.exact)

theorem pos : 0 < d := d_pos h.range

theorem bounds :
    0 < p 2 ∧ 0.155e-6 * (z).dial.W ≤ p 2 ∧ p 2 ≤ 81 * (y).dial.a := by
  rw [←h.level]
  exact Nebula.bounds h.site

theorem radial (hx : High d (q 2 - p 2)) :
    Test q d ∧ Fuzzy (p 2) (q 2) ∧ Fuzzy (q 2) (p 2) := by
  have a := (Fuzzy.refl _).perturb_right h.exact.low hx
  have b := (Fuzzy.refl _).perturb h.exact.low hx
  have band := h.ready.band (p := q) (by
    rw [abs_of_pos (a.pos h.bounds.1)]
    doors [h.bounds, b])
  refine ⟨⟨h.ready, band, region.mpr ?_, ?_⟩, a, b⟩
  · obtain ⟨l, u⟩ := region.mp h.site
    rw [h.level] at l u
    rw [h.ready.chart band]
    exact ⟨l.trans a, b.trans u⟩
  · simpa only [add_sub_cancel] using h.exact.add hx

theorem perturb (hx : High d (q 2 - p 2)) (ha : High window.fee (q 3 - p 3)) :
    Together (hall.ann.pocketChart p) (hall.ann.pocketChart q) := by
  obtain ⟨hq, a, b⟩ := h.radial hx
  have k : High window.fee (p 3 - q 3) := by rw [←neg_sub]; exact ha.neg
  constructor
  · rwa [h.level, hq.level]
  · rwa [h.level, hq.level]
  · intro t
    rw [Dial.admit_pocket h.ready.ann h.band, Dial.admit_pocket h.ready.ann hq.band]
    exact mt (ap_stable k).1
  · intro t
    rw [Dial.admit_pocket h.ready.ann h.band, Dial.admit_pocket h.ready.ann hq.band]
    exact mt (ap_stable k).2

theorem gap (hx : High (window.mx d) (q 2 - p 2)) : High d (q 2 - p 2) :=
  hx.mono (h.ready.good.chain d h.range).2.2.2.1

theorem move (hq : q ∈ box (window.widths d) p) : Test q d :=
  (h.radial (h.gap (hq 2))).1

theorem together (hq : q ∈ box (window.widths d) p) :
    Together (hall.ann.pocketChart p) (hall.ann.pocketChart q) :=
  h.perturb (h.gap (hq 2)) ((hq 3).mono (show _ ≤ window.my d by price_tail [rates h.range]))

end Test

/-! ## Incoming bed: extending widths over the buffer -/

open scoped Matrix

theorem fix_inside {h} (k : Fix h) {v} (hx : h v x ≠ 0) :
    x ∈ window.zone := by
  obtain ⟨a, b⟩ := k.support v x hx
  change ¬Fuzzy (hall.level x) (0.16e-6 * (z).dial.W) at a
  change ¬Fuzzy (8.5 * (y).dial.a) (hall.level x) at b
  rw [zone]
  doors [a, b, lengths]

theorem Ready.fix_wx [ArcTheory] (r : Ready) {h} (k : Fix h) : basin.HasWx h := by
  intro v p hp ha d hd
  by_cases a : hall.ann.pocketChart p ∈ window.zone
  · exact k.wx v p hp a d hd
  have t : Test p d := ⟨r, hp, ha, hd⟩
  refine (Hol.const 0).congr (fun q hq => Eq.symm ?_)
  by_contra he
  have b := t.together hq.2
  have c := fix_inside k he
  exact a ⟨Fuzzy.trans c.1 b.falls, b.rises.trans c.2⟩

section
variable [Cast] [TrayBed] [Hand]

/-- Findings about the tray bed on entry to renewal. -/
structure Buffer : Prop where
  ready : Ready
  width : UniformZ ((y).x * c 93) (Function.uncurry TrayBed.g)
  wx : basin.HasWx TrayBed.g
  symm (v x) : (TrayBed.g v x).IsSymm
  period (v x s t) : sweep.shifts s t →
    TrayBed.g (v+s) (AxK.shiftT t x) = TrayBed.g v x
  axial (v x) : x ∈ basin.zone → ∀ s,
    TrayBed.g v (AxK.rot s x) = AxK.rotM s * TrayBed.g v x * (AxK.rotM s)ᵀ
  near (v x) : x ∈ basin.zone → Price ((y).f * (y).page.v 220)
    (TrayBed.g v x - hall.ann.gCart x)

namespace Buffer
variable (b : Buffer) {h : Bed}
include b

theorem close (k : Fix h) (v) (hx : x ∈ basin.zone) :
    Price ((y).f * (y).page.v 220) (base h v x - hall.ann.gCart x) := by
  change Price _ (TrayBed.g v x + h v x - _)
  rw [add_sub_right_comm]
  exact (b.near v x hx).add ((k.price v x).mono (by price_tail []))

theorem symmetric (k : Fix h) (v x) : (base h v x).IsSymm :=
  (b.symm v x).add (k.symm v x)

theorem time (k : Fix h) (v x s t) (hs : sweep.shifts s t) :
    base h (v+s) (AxK.shiftT t x) = base h v x := by
  change TrayBed.g _ _ + h _ _ = _
  rw [b.period v x s t hs, k.deck.period v x trivial s t hs]
  rfl

theorem basin_deck (k : Fix h) : Deck sweep.shifts basin.zone (base h) where
  period v x _ := b.time k v x
  axial v x hx s := by
    change TrayBed.g _ _ + h _ _ = _
    rw [b.axial v x hx s, k.deck.axial v x trivial s, ←add_mul, ←mul_add]
    rfl

theorem deck (k : Fix h) : Deck sweep.shifts window.zone (base h) :=
  ⟨fun v x _ => b.time k v x,
   fun v x hx => (b.basin_deck k).axial v x (bigger hx)⟩

theorem base_width (k : Fix h) :
    UniformZ basin.width (Function.uncurry (base h)) :=
  ⟨b.width.lifts.add k.width.lifts, fun x =>
    ((b.width.hol x).mono (disc_anti (by price_tail []))).add (k.width.hol x)⟩

variable [ArcTheory]

theorem basin_sound (k : Fix h) : basin.Sound (base h) where
  symm v x _ := b.symmetric k v x
  close v x hx := (b.close k v hx).mono (by price_tail [])
  wx v p hp hb d hd :=
    (b.wx v p hp hb d hd).add (b.ready.fix_wx k v p hp hb d hd)
  lifts := (b.base_width k).lifts.mono (Set.subset_univ _)

theorem sound (k : Fix h) : window.Sound (base h) where
  symm v x _ := b.symmetric k v x
  close v x hx := (b.basin_sound k).close v x (bigger hx)
  wx v p hp hx := (b.basin_sound k).wx v p hp (bigger hx)
  lifts := (b.base_width k).lifts.mono (Set.subset_univ _)

end Buffer

end

theorem fix_zero [ArcTheory] : Fix 0 where
  wx _ _ _ _ _ _ := Hol.const 0
  symm _ _ := Matrix.isSymm_zero
  deck := ⟨fun _ _ _ _ _ _ => rfl, by intros; change 0 = _ * 0 * _; rw [mul_zero, zero_mul]⟩
  width := ⟨LiftsOn.const 0, fun _ => Hol.const 0⟩
  price _ _ := Price.zero
  support _ _ h := (h rfl).elim

/-! ## Comparing stages -/

omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Script]
  [Desk] [Desk.Compact] [Scenario] [Aperture] [Vista] in
private theorem mon_pow (a : ℝ) (n : ℕ) : mon a ^ n = mon (a * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, mon_add]

omit [Aperture] [Vista] in
theorem collar_eq : Hall.collar (y).X = (z).dial.W := by
  change ((mon (-(y).x) ^ c 63)⁻¹)^2 = mon (z).dialPrices.W
  rw [mon_pow, ← mon_neg, mon_pow, Nat.cast_ofNat, W_fee]
  congr 1
  ring

omit [Aperture] [Vista] in
theorem lip_eq : ((y).X ^ 10)⁻¹ = (y).dial.a := by
  change (mon (-(y).x) ^ 10)⁻¹ = mon ((y).x * 10)
  rw [mon_pow, ← mon_neg, Nat.cast_ofNat, neg_mul, neg_neg]

theorem ap_forward {k k' t} (hk : 1 ≤ k) (hk' : k' ≤ 10^9)
    (h : (y).dial.Ap hall.ann k t) : (z).dial.Ap hall.ann k' t := by
  rcases h with a | ⟨i, v, hv, h⟩
  · exact .inl a
  refine .inr ⟨i, v, hv, fun r hr => (h (1/2) (by norm_num)).trans ?_⟩
  have rr : 0 < K.real r := (map_zero K.real).symm.trans_lt (K.real_strictMono hr)
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg rr.le (z).scale.Δ_pos.le))
  have a := mul_le_mul_of_nonneg_right hk (y).scale.Δ_pos.le
  have b := mul_le_mul_of_nonneg_right hk' (z).scale.Δ_pos.le
  unfold Dial.edge
  rw [map_div₀, map_one, map_ofNat]
  linarith only [a, b, sep, (z).scale.Δ_pos]

theorem admit_forward {k k'} (hk : 1 ≤ k) (hk' : k' ≤ 10^9)
    (h : (y).dial.Admit hall.ann k x) : (z).dial.Admit hall.ann k' x :=
  let ⟨q, hq, eq, g⟩ := h
  ⟨q, hq, eq, ap_forward hk hk' g⟩

end

open ZoomCalc Stage Silo
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [TrayBed]

class Ingress : Prop where
  buffer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (hm : Scenario.lane = .main) : Buffer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Nebula
