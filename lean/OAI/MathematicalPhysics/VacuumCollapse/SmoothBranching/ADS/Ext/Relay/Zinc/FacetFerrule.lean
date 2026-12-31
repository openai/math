module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Safeguards on acquisition scores

Scores use a maximum over all slots through a given rank:
`cost`. Sometimes we augment it in order to use continuity
arguments along a path.

* `floorScore`: with the guard keeping low levels in `far`.
* `sideScore`: with the additional guard keeping low levels
  on one side of the separator. These are the scores used in
  the relay atlas for zones (up to clipping).

There's enough definite acquisition (high scores) on a belt and
on a roof that near transition levels the added guards can in
fact be ignored: there the augmented scores are again `cost`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Stage Silo
open Room (Pin)
open Room.Zones (capped)

variable [Zoom]

/-! ## Levels -/

/-- The transition range. -/
def till : Set K := Set.Icc (-18) 18

theorem capped_fee {x : K} {a} (ha : a ∈ fees) (h : capped x a) : x ≤ 18 := by
  simpa only [map_ofNat] using (h 18 (ha.2.trans_lt (by norm_num)))

theorem capped_pull {x y : K} {a} (ha : a ∈ fees) (hx : capped x a)
    (h : ∀ t ∈ till, x ≤ t → y ≤ t) : capped y a := by
  intro b hb
  let r := min (K.real b) 18
  have hb' : -18 ≤ b := le_trans (by norm_num) (ha.1.trans hb.le)
  have kb : -18 ≤ K.real b := by
    simpa only [map_neg, map_ofNat] using K.real_strictMono.monotone hb'
  have hr : r ∈ till := ⟨le_min kb (by norm_num), min_le_right ..⟩
  exact (h r hr (le_min (hx b hb) (capped_fee ha hx))).trans (min_le_left ..)

theorem clip_le_iff {x t : K} (ht : t ∈ till) : clip x ≤ t ↔ x ≤ t := by
  have h : t < 20 := ht.2.trans_lt (by norm_num)
  have l : -20 ≤ t := le_trans (by norm_num) ht.1
  rw [clip, min_le_iff, or_iff_right h.not_ge, max_le_iff, and_iff_right l]

theorem capped_clip {x : K} {a} (ha : a ∈ fees) : capped (clip x) a ↔ capped x a :=
  ⟨fun h => capped_pull ha h fun _ ht => (clip_le_iff ht).mp,
    fun h => capped_pull ha h fun _ ht => (clip_le_iff ht).mpr⟩

variable [Request] [Design] [Forecast] [PiecerAll]

section
variable {c : Coupon} {j : ℤ} {d w : Bool} {x : Pin} {t : K} {X : Token}

theorem cost_le_iff (ht : t ∈ till) : cost c j d w x ≤ t ↔
    ∀ X : Token, X.Valid → X.rank ≤ j → value c X d w x ≤ t := by
  have h : t < 20 := ht.2.trans_lt (by norm_num)
  have l : -75 ≤ t := le_trans (by norm_num) ht.1
  exact through_le_iff.trans ((or_iff_right h.not_ge).trans (and_iff_right l))

theorem value_le_cost (h : cost c j d w x ≤ 18) (hX : X.Valid) (hr : X.rank ≤ j) :
    value c X d w x ≤ cost c j d w x :=
  have h' : cost c j d w x < 20 := h.trans_lt (by norm_num)
  ((through_le_iff.mp (le_refl (cost c j d w x))).resolve_left h'.not_ge).2 X hX hr

theorem attains_cost (h : cost c j d w x ∈ till) :
    ∃ X : Token, X.Valid ∧ X.rank ≤ j ∧ value c X d w x = cost c j d w x := by
  have e := (le_through_iff.mp (le_refl (cost c j d w x))).2
  have l : -75 < cost c j d w x := lt_of_lt_of_le (by norm_num) h.1
  obtain ⟨X,hX,hr,he⟩ := e.resolve_left l.not_ge
  exact ⟨X,hX,hr,le_antisymm (value_le_cost h.2 hX hr) he⟩

theorem capped_cost {a} (ha : a ∈ fees) :
    capped (cost c j d w x) a ↔
      ∀ X : Token, X.Valid → X.rank ≤ j → capped (value c X d w x) a := by
  constructor
  · exact fun h X hX hr => capped_pull ha h fun _ ht hc => (cost_le_iff ht).mp hc X hX hr
  · intro h b hb
    have low : -75 ≤ b := le_trans (by norm_num) (ha.1.trans hb.le)
    exact through_le_iff.mpr (.inr
      ⟨by simpa only [map_neg, map_ofNat] using K.real_strictMono.monotone low,
        fun X hX hr => h X hX hr b hb⟩)

theorem cost_lower : -75 ≤ cost c j d w x :=
  (through_mem ..).1

theorem cost_trim :
    cost c (min j 9) d w x = cost c j d w x := by
  rcases le_total j 9 with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact (through_large h).symm

end

/-! ## Augmented scores -/

variable [Block] [Grain] [Peaks]

section
variable (c : Coupon)

/-- Through with the floor guard. -/
def floorScore (j : ℤ) (d w : Bool) (x : Pin) : K :=
  max (cost c j d w x) (water c.y.hall x.2)

/-- Surcharge for a side. -/
def tax (h : Hall K) (P : Panel) (x : KV 4) : K :=
  let q := (h.R x - cut x) / gamma h
  if P = .lower then q else -q

/-- With a side guard as well. -/
def sideScore (P : Panel) (d : Bool) (x : Pin) : K :=
  max (floorScore c 9 d (P == .wide) x) (tax c.y.hall P x.2)

/-- The intended readings from the atlas of a coupon. -/
structure Display [Loom] : Prop where
  hall (d) : (c.day d).hall = c.y.hall
  through (j d x) : (page (c.day d) x.1).through j x.2 = cost c j d false x
  panel (P : Panel) (d x) :
    P.read (page (c.day d) x.1) x.2 = clip (sideScore c P d x)

end

namespace Display

variable [Loom] {c : Coupon} (h : Display c)
include h

theorem low_iff {j d a x} :
    x ∈ low (c.day d) j a ↔ far c.y.hall x.2 ∧ capped (cost c j d false x) a := by
  rw [low, Set.mem_ofPred, h.hall, h.through]

theorem low_trim {j d a} :
    low (c.day d) (min j 9) a = low (c.day d) j a :=
  Set.ext fun _ => by rw [h.low_iff, h.low_iff, cost_trim]

theorem zone_iff {P d x a} (ha : a ∈ fees) :
    x ∈ zone (c.day d) P a ↔ capped (sideScore c P d x) a := by
  rw [zone, Set.mem_ofPred, h.panel, capped_clip ha]

end Display

section
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
variable {p : Province} {e : Ensemble}

omit [PiecerAll] [Grain] [Peaks] in
theorem daily (he : e.OK p) (d) :
    Event p (e.day d).i (e.coupon.day d) (e.day d).w := by
  cases d <;> exact he.day _

variable [Loom] [Facia] [HarmonyLoom]

theorem displayed (he : e.OK p) : Display e.coupon where
  hall d := (daily he d).hall.trans he.y.hall.symm
  through j d x := by
    rw [HarmonyLoom.loom_eq]
    rfl
  panel P d x := by
    have hh : (shadowCard (e.coupon.day d).print).hall = e.coupon.y.hall := by
      rw [(daily he d).card]
      exact he.y.hall.symm
    rw [HarmonyLoom.loom_eq]
    change P.read (atlas (shadowCard (e.coupon.day d).print).hall _ _ cut) _ = _
    rw [hh]
    cases P <;> rfl

end

/-! ## Ground conditions -/

/-- Scales for the guards. -/
structure Ground (h : Hall K) : Prop where
  pos : 0 < h.d
  thick : 100 * gamma h ≤ 2 * p^30
  gap (x) : cut x + 100 * gamma h ≤ peak x - h.d ^ s 271.7
  level : Lifts h.level
  radius : Lifts h.R
  cut : Lifts Zinc.cut

namespace Ground

omit [PiecerAll] [Forecast]

variable {h : Hall K} (G : Ground h)
include G

theorem gamma_pos : 0 < gamma h := pow_pos G.pos _

theorem floor_pos : 0 < h.d ^ s 630 := pow_pos G.pos _

/-- Off the belt: the floor guard charges high or is negligible. -/
theorem water_gap {x} (hx : h.level x ∉ Set.Icc (0.97 * h.d ^ s 630) (2 * h.d ^ s 630)) :
    (18 < water h x ∧ ¬far h x) ∨ (water h x ≤ -100 ∧ far h x) := by
  rcases lt_or_ge (h.level x) (0.97 * h.d ^ s 630) with l | l
  · have e : (0.03:K) < (h.d ^ s 630 - h.level x) / h.d ^ s 630 :=
      (lt_div_iff₀ G.floor_pos).mpr (by linarith)
    left
    unfold water far
    constructor <;> linarith [G.floor_pos]
  · have r : 2 * h.d ^ s 630 < h.level x := lt_of_not_ge fun u => hx ⟨l,u⟩
    have e : (h.d ^ s 630 - h.level x) / h.d ^ s 630 < -1 :=
      (div_lt_iff₀ G.floor_pos).mpr (by linarith)
    right
    unfold water far
    constructor <;> linarith [G.floor_pos]

/-- Similarly off the roof. -/
theorem tax_gap {x P} (hx : ¬roof h x) :
    (18 < tax h P x ∧ ¬side h P x) ∨
    (tax h P x ≤ -100 ∧ side h P x ∧ sideClear h P x) := by
  unfold tax side sideClear
  dsimp only
  rcases lt_or_ge (h.R x) (Zinc.cut x - 2 * p^30) with l | l
  · have e : (h.R x - Zinc.cut x) / gamma h < -100 :=
      (div_lt_iff₀ G.gamma_pos).mpr (by linarith [G.thick])
    have hx' : h.R x < Zinc.cut x := by linarith [G.thick, G.gamma_pos]
    split
    · exact Or.inr ⟨e.le, hx'.le, l⟩
    · exact Or.inl ⟨by linarith only [e], hx'.not_ge⟩
  · have r : peak x - h.d ^ s 271.7 < h.R x := lt_of_not_ge fun u => hx ⟨l,u⟩
    have e : 100 < (h.R x - Zinc.cut x) / gamma h :=
      (lt_div_iff₀ G.gamma_pos).mpr (by linarith [G.gap x])
    have hx' : Zinc.cut x < h.R x := by linarith [G.gap x, G.gamma_pos]
    split
    · exact Or.inl ⟨(by norm_num : (18:K) < 100).trans e, hx'.not_ge⟩
    · exact Or.inr ⟨by linarith only [e], hx'.le, r⟩

theorem lifts_water : Lifts (water h) :=
  .mul (.const _) (.div (.sub (.const _) G.level) (.const _) fun _ _ => G.floor_pos.ne')

theorem lifts_tax (P) : Lifts (tax h P) := by
  have e := (G.radius.sub G.cut).div (.const _) (fun _ _ => G.gamma_pos.ne')
  unfold tax
  by_cases hp : P = .lower
  · simpa only [ite_eq_left hp] using e
  · simpa only [ite_eq_right hp] using e.neg

theorem crown_side {P x} (hx : side h P x) (hp : P ≠ .lower) : crown h x := by
  rw [side, ite_eq_right hp] at hx
  exact le_trans (sub_le_self _ (mul_nonneg (by norm_num) G.gamma_pos.le)) hx

end Ground

/-! ## Putting in the guards -/

variable [Loom] [Iron]

/-- Working conditions for a coupon. -/
structure Brass (c : Coupon) : Prop extends Rich c, Display c where
  ground : Ground c.y.hall

namespace Brass

variable {c : Coupon} (b : Brass c)
include b

theorem lifts_cost (j d w) : Lifts (cost c j d w) := by
  have aux (l : List Token) (hl : ∀ X ∈ l, X.Valid) :
      Lifts (fun x => l.foldr (fun X y => max (value c X d w x) y) (-75)) := by
    induction l with
    | nil => exact .const _
    | cons X t ih =>
      exact .max ((b.slot (hl X (.head t))).value_lifts ..)
        (ih fun Y hY => hl Y (.tail X hY))
  exact .min (.const _) (aux _ fun _ hx =>
    mem_tokens.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).1)

theorem lifts_floorScore (j d w) : Lifts (floorScore c j d w) :=
  (b.lifts_cost ..).max (b.ground.lifts_water.comp (.snd .id) fun _ _ => trivial)

theorem lifts_sideScore (P d) : Lifts (sideScore c P d) :=
  (b.lifts_floorScore ..).max ((b.ground.lifts_tax P).comp (.snd .id) fun _ _ => trivial)

variable {j : ℤ} {d w : Bool} {x : Pin} {P : Panel}

theorem either_water (hj : 4 ≤ j) (hc : cost c j d w x ≤ 18) :
    (18 < floorScore c j d w x ∧ ¬far c.y.hall x.2) ∨
      (floorScore c j d w x = cost c j d w x ∧ far c.y.hall x.2) := by
  have e : c.y.hall.level x.2 ∉
      Set.Icc (0.97 * c.y.hall.d ^ s 630) (2 * c.y.hall.d ^ s 630) := by
    intro hx
    obtain ⟨X,hX,hv,hr⟩ := b.belt d w x hx
    have le := hv.trans ((value_le_cost hc hX (hr.trans hj)).trans hc)
    norm_num at le
  rcases b.ground.water_gap e with ⟨l,h⟩|⟨l,h⟩
  · exact Or.inl ⟨l.trans_le (le_max_right ..), h⟩
  · exact Or.inr ⟨max_eq_left (l.trans (le_trans (by norm_num) cost_lower)), h⟩

theorem floor_good (hj : 4 ≤ j) (hf : floorScore c j d w x ≤ 18) :
    floorScore c j d w x = cost c j d w x ∧ far c.y.hall x.2 :=
  (b.either_water hj ((le_max_left ..).trans hf)).resolve_left fun h => h.1.not_ge hf

theorem floor_far (hj : 4 ≤ j) (hc : cost c j d w x ≤ 18) (hf : far c.y.hall x.2) :
    floorScore c j d w x = cost c j d w x :=
  ((b.either_water hj hc).resolve_left fun h => h.2 hf).1

theorem low_floor {a} (ha : a ∈ fees) (hj : 4 ≤ j) :
    x ∈ low (c.day d) j a ↔ capped (floorScore c j d false x) a := by
  rw [b.low_iff]
  constructor
  · rintro ⟨hf,hc⟩
    rw [b.floor_far hj (capped_fee ha hc) hf]
    exact hc
  · intro hf
    obtain ⟨e,h⟩ := b.floor_good hj (capped_fee ha hf)
    exact ⟨h, e ▸ hf⟩

theorem either_tax (hc : cost c 9 d (P == .wide) x ≤ 18) :
    (18 < sideScore c P d x ∧ ¬side c.y.hall P x.2) ∨
      (sideScore c P d x = floorScore c 9 d (P == .wide) x ∧
        side c.y.hall P x.2 ∧ sideClear c.y.hall P x.2) := by
  have e : ¬roof c.y.hall x.2 := by
    intro hx
    obtain ⟨X,hX,hv,-⟩ := b.roof (x := x) hx d (P == .wide)
    have le := hv.trans ((value_le_cost hc hX X.rank_mem.2).trans hc)
    norm_num at le
  rcases b.ground.tax_gap (P := P) e with ⟨l,h⟩|⟨l,h⟩
  · exact Or.inl ⟨l.trans_le (le_max_right ..), h⟩
  · exact Or.inr ⟨max_eq_left (l.trans
      (le_trans (by norm_num) (cost_lower.trans (le_max_left ..)))), h⟩

theorem side_good (hs : sideScore c P d x ≤ 18) :
    sideScore c P d x = cost c 9 d (P == .wide) x ∧
      far c.y.hall x.2 ∧ side c.y.hall P x.2 ∧ sideClear c.y.hall P x.2 := by
  have hf := (le_max_left ..).trans hs
  obtain ⟨e,h⟩ := b.floor_good (by decide) hf
  obtain ⟨e',h'⟩ := (b.either_tax ((le_max_left ..).trans hf)).resolve_left
    (fun l => l.1.not_ge hs)
  exact ⟨e'.trans e,h,h'⟩

theorem zone_cost {a} (ha : a ∈ fees) :
    x ∈ zone (c.day d) P a ↔ far c.y.hall x.2 ∧ side c.y.hall P x.2 ∧
      capped (cost c 9 d (P == .wide) x) a := by
  rw [b.zone_iff ha]
  constructor
  · intro hs
    obtain ⟨e,hf,h,-⟩ := b.side_good (capped_fee ha hs)
    exact ⟨hf,h,e ▸ hs⟩
  · rintro ⟨hf,h,hc⟩
    obtain ⟨e,-⟩ := (b.either_tax (capped_fee ha hc)).resolve_left (fun l => l.2 h)
    rw [e, b.floor_far (by decide) (capped_fee ha hc) hf]
    exact hc

theorem clear {a} (ha : a ∈ fees) (hx : x ∈ zone (c.day d) P a) :
    sideClear c.y.hall P x.2 :=
  (b.side_good (capped_fee ha ((b.zone_iff ha).mp hx))).2.2.2

/-- A low cost certifies that there are no cores to excuse replies. -/
theorem anchor {q} (hq : Domain c q) (hc : cost c q.rank q.base q.wide q.x ≤ 18) :
    Anchor c q := by
  refine ⟨hq, fun {X} hX hr hx => ?_⟩
  have le := ((b.slot hX).solid hq hr hx).trans ((value_le_cost hc hX hr).trans hc)
  norm_num at le

end Brass

end

/-!
# Using individual replies

At a contact (query), an activated sleeve issues a reply
describing its depth. Here we use properties of sleeves one at a
time.

* Comparing current with next valuation gives a definite advance
  of the acquisition regions. In the wide upper zone we get at
  least same-level inclusion.
* Comparing ordinary with wide valuation gives nesting of zones.
* The aperture flags used in solving have stayed off the very
  low valuations.
* We calculate the derivative of a sleeve valuation, at active
  levels, in terms of depth slopes.

We'll use also contacts between *two* sleeves in the movement
arguments.
-/

section
open ZoomCalc
open Room (Pin)
open Room.Zones (capped)

/-! ## Halo and level calculations -/

/-- Pay a new threshold when getting inclusion. -/
def returnFee (w : Bool) (a : ℝ) : ℝ :=
  if w then a else -17.6

theorem returnFee_mem {a} (ha : a ∈ fees) (w) : returnFee w a ∈ fees := by
  unfold returnFee
  split
  · exact ha
  · exact ⟨le_rfl, ha.1.trans ha.2⟩

theorem dark_fee : -8.1 ∈ fees := ⟨by norm_num, by norm_num⟩

variable [Zoom]

section
variable {x y z : K} {a b : ℝ}

theorem cap_le (hx : x ≤ y) (h : capped y a) : capped x a :=
  fun _ ht => hx.trans (h _ ht)

theorem cap_low (ha : a ∈ fees) (h : x ≤ -18) : capped x a := by
  intro t ht
  have e : -18 ≤ t := le_trans (by norm_num) (ha.1.trans ht.le)
  exact h.trans (by simpa only [map_neg, map_ofNat] using K.real_strictMono.monotone e)

theorem cap_lt_real (h : capped x a) (hb : a < b) : x < K.real b :=
  let ⟨_,hl,hr⟩ := exists_between hb
  (h _ hl).trans_lt (K.real_strictMono hr)

theorem cap_dark (h : capped x (-8.1)) : x < -8 := by
  simpa only [map_neg, map_ofNat] using cap_lt_real h (by norm_num : (-8.1:ℝ) < -8)

theorem cap_raise (h : capped x a) (hy : capped (y-x) 0) : capped y a := by
  intro t ht
  obtain ⟨b,hb,hr⟩ := exists_between ht
  have l := hy _ (sub_pos.mpr hr)
  rw [map_sub] at l
  linarith only [l,h _ hb]

theorem cap_high (h : High 0 x) : capped x 0 := by
  intro t ht
  have ht' := K.real_strictMono ht
  rw [map_zero] at ht'
  have u := h.abs_lt (ExactPrice.real ht.ne').low
  exact (le_abs_self _).trans (u.le.trans_eq (abs_of_pos ht'))

/-- Removing the clipping of a valuation. -/
def scaleClip (x : K) : K := min 30 (max (-70) x)

theorem scaleClip_le (hx : x ∈ till) : scaleClip y ≤ x ↔ y ≤ x := by
  have l : -70 ≤ x := le_trans (by norm_num) hx.1
  have h : x < 30 := hx.2.trans_lt (by norm_num)
  rw [scaleClip, min_le_iff, or_iff_right h.not_ge, max_le_iff, and_iff_right l]

theorem cap_scaleClip (ha : a ∈ fees) : capped (scaleClip y) a ↔ capped y a :=
  ⟨fun h => capped_pull ha h fun _ ht => (scaleClip_le ht).mp,
    fun h => capped_pull ha h fun _ ht => (scaleClip_le ht).mpr⟩

theorem scaleClip_eq (hx : x ∈ Set.Ioo (-70) 30) : scaleClip x = x := by
  rw [scaleClip, max_eq_right hx.1.le, min_eq_right hx.2.le]

theorem scaleClip_inner (h : scaleClip x ∈ Set.Ioo (-70) 30) : scaleClip x = x := by
  have l := ((lt_max_iff.mp (lt_min_iff.mp h.1).2).resolve_left (lt_irrefl _))
  have u := (min_lt_iff.mp h.2).resolve_left (lt_irrefl _)
  exact scaleClip_eq ⟨l,(le_max_right ..).trans_lt u⟩

/-- Increasing the denominator for an upper bound on a depth. -/
theorem cap_depth (ha : a ∈ fees) (hz : 0 < z)
    (hy : z ≤ y) (h : capped (x / z - 50) a) :
    capped (x / y - 50) a :=
  capped_pull ha h fun t ht hx =>
    sub_le_iff_le_add.mpr <| (div_le_iff₀ (hz.trans_le hy)).mpr <|
      ((div_le_iff₀ hz).mp (sub_le_iff_le_add.mp hx)).trans
        (mul_le_mul_of_nonneg_left hy (by linarith only [ht.1]))

theorem high_depth (hz : 0 < z) (hy : z ≤ y) (h : High 0 (x / z)) :
    High 0 (x / y) := by
  apply h.of_abs_le
  rw [abs_div, abs_div, abs_of_pos hz, abs_of_pos (hz.trans_le hy)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hz hy

end

/-- Advance estimate: the next-year sleeve is deeper
(smaller retreat, stable depth) so where next valuation
is low, current valuation is *very* low. -/
theorem retreat_gain {D E D' E' : K}
    (hp : 0 < E) (hp' : 0 < E')
    (hs : High 0 (E' / E)) (hd : High 0 ((D' - D) / E))
    (h : D' / E' - 50 ≤ 18) :
    D / E - 50 ≤ -18 := by
  have l : D' ≤ 68 * E' := (div_le_iff₀ hp').mp (by linarith only [h])
  have u := div_le_div_of_nonneg_right l hp.le
  rw [mul_div_assoc] at u
  have v : High 0 (E' / E * 68) := by
    simpa only [map_ofNat, add_zero] using hs.mul_price (Price.real 68)
  have r := cap_high (v.sub hd) 32 (by norm_num)
  rw [sub_div, map_ofNat] at r
  linarith only [r,u]

/-! ## A query and its activation -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks]

def eligible (c : Coupon) (q : Query) (w : Bool) : Prop :=
  w → q.high ∧ Top c.y.hall q

variable {c : Coupon} {q : Query} {d w : Bool}
variable {X : Token} {x : Pin} {a : ℝ} {j : ℤ}

theorem eligible_false : eligible c q false := fun h => Bool.noConfusion h

omit [Forecast] [Grain] [Peaks] in
theorem center_in {h} : q.x ∈ nudge h q := .inl rfl

/-- A probe, high if testing wide. -/
def testProbe (j : ℤ) (d w : Bool) (x : Pin) : Query := ⟨w,j,w,d,x⟩

theorem short_domain (hf : far c.y.hall x.2) (hj : j ∈ Set.Icc 3 9) :
    Domain c (testProbe j d false x) :=
  ⟨hj, Or.inl hf, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem rim_domain (hf : 0.865 * c.y.slip.dial.Hdiam ≤ c.y.hall.level x.2) :
    Domain c (testProbe 3 false false x) :=
  ⟨⟨by exact le_refl 3, by exact (by decide : (3:ℤ) ≤ 9)⟩,
    Or.inr ⟨rfl,rfl,hf⟩, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem crown_domain (hf : far c.y.hall x.2) (hs : crown c.y.hall x.2) :
    Domain c ⟨true,9,w,d,x⟩ :=
  ⟨⟨(by decide : (3:ℤ) ≤ 9),le_rfl⟩, Or.inl hf, fun _ => Or.inl ⟨rfl,hs⟩,
    fun _ => ⟨rfl,rfl,hs⟩⟩

theorem Ground.zone_domain (G : Ground c.y.hall) {P : Panel}
    (hf : far c.y.hall x.2) (hs : side c.y.hall P x.2) :
    Domain c (testProbe 9 d (P == .wide) x) := by
  by_cases h : P = .wide
  · subst P
    exact crown_domain hf (G.crown_side hs (by decide))
  · rw [beq_eq_false_iff_ne.mpr h]
    exact short_domain hf ⟨by decide,le_rfl⟩

namespace Reply

omit [Forecast] [Grain] [Peaks]

/-- Whether the denominator is actually replaced. -/
def broad (r : Reply) (w : Bool) : Prop :=
  w ∧ r.tag = some .upper

/-- Unclipped valuation in a reply. -/
def raw (h : Hall K) (r : Reply) (d w : Bool) (y : Pin) : K :=
  r.D d y / r.cost h d w y - 50

variable {h : Hall K} {r : Reply}

theorem cost_broad (hb : r.broad w) : r.cost h d w = fun _ => gamma h :=
  ite_eq_left (Bool.and_eq_true_iff.mpr ⟨hb.1, beq_iff_eq.mpr hb.2⟩)

theorem cost_basic (hb : ¬r.broad w) : r.cost h d w = r.E d :=
  ite_eq_right fun e =>
    let ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp e
    hb ⟨hw, beq_iff_eq.mp ht⟩

theorem cost_false : r.cost h d false = r.E d :=
  cost_basic fun e => Bool.noConfusion e.1

end Reply

variable [PiecerAll] [Iron]

theorem Anchor.due_val (h : Anchor c q) (hX : X.Valid) (hr : X.rank ≤ q.rank)
    (hw : eligible c q w) (hv : -69 ≤ value c X d w q.x) : Due c q X :=
  ⟨hX,hr,h, q.x,center_in,d, Or.inl ⟨w,hw,hv⟩⟩

theorem Anchor.due_flag (h : Anchor c q) (hX : X.Valid) (hr : X.rank ≤ q.rank)
    (hf : (Iron.get c X).flag d q.x) : Due c q X :=
  ⟨hX,hr,h, q.x,center_in,d, Or.inr (Or.inr hf)⟩

theorem Anchor.pay (h : Anchor c q) (ha : a ∈ fees) (hw : eligible c q w)
    (test : ∀ X, Due c q X → capped (value c X d w q.x) a) :
    capped (cost c q.rank d w q.x) a := by
  refine (capped_cost ha).mpr (fun X hX hr => ?_)
  rcases le_total (value c X d w q.x) (-69) with l|l
  · exact cap_low ha (l.trans (by norm_num))
  · exact test X (h.due_val hX hr hw l)

/-! ## Using one reply -/

namespace Brass

variable [Loom] (b : Brass c)
include b

section

variable (h : Due c q X)
include h
local notation "rep" => reply c X q
local notation "H" => c.y.hall

theorem current : Current c X q rep :=
  (b.slot h.valid).current h

theorem pos (d) : 0 < (rep).E d q.x := (b.current h).pos d center_in

theorem formula (hw : eligible c q w) (d) :
    value c X d w =ᶠ[nhdsZ q.x] fun y => scaleClip ((rep).raw H d w y) :=
  (b.current h).value d w hw center_in

theorem reading (hw : eligible c q w) :
    value c X d w q.x = scaleClip ((rep).raw H d w q.x) :=
  eq_of_eventuallyEq_nhdsZ (b.formula h hw d)

theorem capped_read (ha : a ∈ fees) (hw : eligible c q w) :
    capped (value c X d w q.x) a ↔ capped ((rep).raw H d w q.x) a := by
  rw [b.reading h hw, cap_scaleClip ha]

theorem width (hq : q.high) (d) : (rep).E d q.x ≤ gamma H :=
  (((b.slot h.valid).high h hq).width d center_in).trans
    (by linarith only [b.ground.gamma_pos])

theorem cost_pos (d w) : 0 < (rep).cost H d w q.x := by
  by_cases hb : (rep).broad w
  · rw [Reply.cost_broad hb]
    exact b.ground.gamma_pos
  · rw [Reply.cost_basic hb]
    exact b.pos h _

theorem capped_val (ha : a ∈ fees) (hw : eligible c q w) :
    capped (value c X d w q.x) a ↔
    capped ((rep).D d q.x / (rep).cost H d w q.x) (a + 50) := by
  rw [b.capped_read h ha hw, Reply.raw]
  constructor
  · intro g t ht
    have r := g (t - 50) (lt_sub_iff_add_lt.mpr ht)
    rw [map_sub, map_ofNat] at r
    exact (sub_le_sub_iff_right _).mp r
  · intro g t ht
    have r := g (t + 50) (by simpa)
    rw [map_add, map_ofNat] at r
    exact sub_le_iff_le_add.mpr r

theorem val_le {z : K} (hz : z ∈ till) (hw : eligible c q w) :
    value c X d w q.x ≤ z ↔ (rep).D d q.x ≤ (z + 50) * (rep).cost H d w q.x := by
  rw [b.reading h hw, scaleClip_le hz, Reply.raw, sub_le_iff_le_add, div_le_iff₀ (b.cost_pos h ..)]

/-- Advance, single slot, when activated for both years (just
one activation test suffices). -/
theorem slot_gain (ha : a ∈ fees) (hw : eligible c q w) (pair : c.pair)
    (hv : capped (value c X true w q.x) a) :
    capped (value c X false w q.x) (returnFee w a) := by
  rw [b.capped_read h ha hw, Reply.raw] at hv
  rw [b.capped_read h (returnFee_mem ha _) hw, Reply.raw]
  have hd := (b.current h).drift pair center_in
  by_cases hb : (rep).broad w
  · rw [Reply.cost_broad hb] at hv
    rw [returnFee, ite_eq_left hb.1, Reply.cost_broad hb]
    apply cap_raise hv
    rw [sub_sub_sub_cancel_right, ← sub_div, ← neg_sub, neg_div]
    exact cap_high (high_depth (b.pos h _) (b.width h (hw hb.1).1 _) hd).neg
  · rw [Reply.cost_basic hb] at hv
    rw [Reply.cost_basic hb]
    exact cap_low (returnFee_mem ha _) (retreat_gain (b.pos h _) (b.pos h _)
      ((b.current h).shrink pair center_in) hd (capped_fee ha hv))

/-- From low to low wide, single slot. -/
theorem slot_nest (ha : a ∈ fees) (hw : eligible c q true)
    (hv : capped (value c X d false q.x) a) :
    capped (value c X d true q.x) a := by
  rw [b.capped_read h ha eligible_false, Reply.raw, Reply.cost_false] at hv
  rw [b.capped_read h ha hw, Reply.raw]
  by_cases hb : (rep).broad true
  · rw [Reply.cost_broad hb]
    exact cap_depth ha (b.pos h _) (b.width h (hw rfl).1 _) hv
  · rw [Reply.cost_basic hb]
    exact hv

theorem normal_val (hw : eligible c q w)
    (hok : w = true → X.role ≠ .mate ∧ X.role ≠ .pole) (d) :
    value c X d w q.x = value c X d false q.x := by
  have hb : ¬(rep).broad w := by
    intro hw'
    obtain ⟨hq,ht⟩ := hw hw'.1
    have e : topPanel X.role = some .upper :=
      (((b.slot h.valid).high h hq).top ht).2.symm.trans hw'.2
    have := hok hw'.1
    revert e this
    cases X.role <;> decide
  rw [b.reading h hw, b.reading h eligible_false, Reply.raw, Reply.cost_basic hb,
    Reply.raw, Reply.cost_false]

theorem no_flag (hv : capped (value c X d false q.x) (-8.1)) :
    ¬(Iron.get c X).flag d q.x := by
  intro hf
  have ge : 42 ≤ (rep).D d q.x / (rep).E d q.x :=
    (le_div_iff₀ (b.pos h d)).mpr ((b.slot h.valid).flag h center_in hf)
  rw [b.capped_read h dark_fee eligible_false, Reply.raw, Reply.cost_false] at hv
  linarith only [cap_dark hv, ge]

end

/-! ## Combined -/

theorem anchor_fee (ha : a ∈ fees) (hq : Domain c q)
    (hc : capped (cost c q.rank q.base q.wide q.x) a) : Anchor c q :=
  b.anchor hq (capped_fee ha hc)

/-- Gain: querying on the next year when the new cost is low. -/
theorem gain (ha : a ∈ fees) (pair : c.pair) (hq : Domain c q)
    (hd : q.base = true) (hc : capped (cost c q.rank true q.wide q.x) a) :
    capped (cost c q.rank false q.wide q.x) (returnFee q.wide a) := by
  have anchor := b.anchor_fee ha hq (hd.symm ▸ hc)
  exact anchor.pay (returnFee_mem ha _) hq.wide fun X h =>
    b.slot_gain h ha hq.wide pair ((capped_cost ha).mp hc X h.valid h.rank)

theorem advance (pair : c.pair) (ha : a ∈ fees) (hj : 3 ≤ j) :
    low c.z j a ⊆ low c.y j (-17.6) := by
  change low (c.day true) j _ ⊆ low (c.day false) j _
  intro x
  rw [b.low_iff, b.low_iff, ← cost_trim (j := j), ← cost_trim (j := j)]
  rintro ⟨hf,hc⟩
  have q : Domain c (testProbe (min j 9) true false x) :=
    short_domain hf ⟨le_min hj (by decide), min_le_right ..⟩
  exact ⟨hf,b.gain ha pair q rfl hc⟩

theorem advance_zone (P) (pair : c.pair) (ha : a ∈ fees) :
    zone c.z P a ⊆ zone c.y P (if P = .wide then a else -17.6) := by
  have eq : (if P = .wide then a else -17.6) = returnFee (P == .wide) a := by
    simp [returnFee]
  rw [eq]
  intro x hx
  obtain ⟨hf,hs,hc⟩ := (b.zone_cost (d := true) ha).mp hx
  exact (b.zone_cost (d := false) (returnFee_mem ha _)).mpr
    ⟨hf,hs,b.gain ha pair (b.ground.zone_domain (d := true) hf hs) rfl hc⟩

/-- Nesting: high query without wide; then switch to wide. -/
theorem nest (d) (ha : a ∈ fees) : zone (c.day d) .upper a ⊆ zone (c.day d) .wide a := by
  intro x
  rw [b.zone_cost ha, b.zone_cost ha]
  rintro ⟨hf,hs,hc⟩
  refine ⟨hf,hs,?_⟩
  have top := b.ground.crown_side hs (by decide)
  have h : Anchor c ⟨true,9,false,d,x⟩ := b.anchor_fee ha (crown_domain hf top) hc
  have hw : eligible c ⟨true,9,false,d,x⟩ true := fun _ => ⟨rfl,rfl,top⟩
  exact h.pay ha hw fun X hx =>
    b.slot_nest hx ha hw ((capped_cost ha).mp hc X hx.valid hx.rank)

theorem dark_q (hq : Domain c q)
    (hc : capped (cost c q.rank q.base q.wide q.x) (-8.1))
    (hX : X.Valid) (hr : X.rank ≤ q.rank)
    (hok : q.wide → X.role ≠ .mate ∧ X.role ≠ .pole) :
    ¬(Iron.get c X).flag q.base q.x := by
  intro hf
  have h := (b.anchor_fee dark_fee hq hc).due_flag hX hr hf
  apply b.no_flag h _ hf
  rw [← b.normal_val h hq.wide hok]
  exact (capped_cost dark_fee).mp hc X hX hr

theorem dark (hX : X.Valid) (hr : X.rank ≤ j) (hx : x ∈ low (c.day d) j (-8.1)) :
    ¬(Iron.get c X).flag d x := by
  rw [← b.low_trim, b.low_iff] at hx
  have r := le_min hr X.rank_mem.2
  have q : Domain c (testProbe (min j 9) d false x) :=
    short_domain hx.1 ⟨X.rank_mem.1.trans r, min_le_right ..⟩
  exact b.dark_q q hx.2 hX r (fun h => Bool.noConfusion h)

theorem dark_wide (hX : X.Valid) (hm : X.role ≠ .mate) (hp : X.role ≠ .pole)
    (hx : x ∈ zone (c.day d) .wide (-8.1)) :
    ¬(Iron.get c X).flag d x := by
  obtain ⟨hf,hs,hc⟩ := (b.zone_cost dark_fee).mp hx
  exact b.dark_q (b.ground.zone_domain hf hs) hc hX X.rank_mem.2 (fun _ => ⟨hm,hp⟩)

/-! ## Differentiating an active valuation -/

variable (h : Due c q X)
include h
local notation "r" => reply c X q
local notation "H" => c.y.hall

theorem hol_D (d) : HolAt ((r).D d) q.x := (b.current h).depth d center_in

theorem hol_E (d) : HolAt ((r).E d) q.x := (b.current h).retreat d center_in

theorem hol_Z (d α) : HolAt ((r).Z d α) q.x :=
  (b.hol_D h _).sub (.mul (.const _) (b.hol_E h _))

theorem hol_cost (d w) : HolAt ((r).cost H d w) q.x := by
  unfold Reply.cost
  split
  · exact .const _
  · exact b.hol_E h d

variable [ArcTheory]

theorem hol_raw (d w) : HolAt ((r).raw H d w) q.x :=
  ((b.hol_D h _).div (b.hol_cost h ..) (b.cost_pos h ..).ne').sub (.const _)

theorem slope_smul (d α) (k : K) (τ : KV 4) :
    (r).slope d α q.x (k • τ) = k * (r).slope d α q.x τ := by
  have eq : ((0,k • τ) : Pin) = k • ((0,τ) : Pin) := by
    exact Prod.ext (smul_zero k).symm rfl
  unfold Reply.slope
  rw [eq]
  exact (b.hol_Z h ..).difZ_dir_smul ..

theorem slope_eq (d α τ) :
    (r).slope d α q.x τ =
      difZ ((r).D d) q.x (0,τ) - α * difZ ((r).E d) q.x (0,τ) := by
  unfold Reply.slope Reply.Z
  rw [(b.hol_D h d).difZ_sub (.mul (.const _) (b.hol_E h d))]
  exact congrArg _ ((b.hol_E h d).difZ_const_smul ..)

theorem dif_raw (d w τ) :
    difZ ((r).raw H d w) q.x (0,τ) =
      (difZ ((r).D d) q.x (0,τ) -
        ((r).D d q.x / (r).cost H d w q.x) * difZ ((r).cost H d w) q.x (0,τ)) /
        (r).cost H d w q.x := by
  have hn := (b.cost_pos h d w).ne'
  unfold Reply.raw
  rw [((b.hol_D h d).div (b.hol_cost h ..) hn).difZ_sub (.const _),
    (b.hol_D h d).difZ_div (b.hol_cost h ..) hn, difZ_const, sub_zero]
  field_simp

variable (hw : eligible c q w)
    (hv : value c X d w q.x ∈ Set.Icc (-57) 18)
include hw hv

omit [ArcTheory] in
theorem raw_range : (r).raw H d w q.x ∈ Set.Icc (-57) 18 := by
  rw [b.reading h hw] at hv
  have e := scaleClip_inner
    ⟨lt_of_lt_of_le (by norm_num) hv.1, hv.2.trans_lt (by norm_num)⟩
  exact e ▸ hv

theorem active : value c X d w =ᶠ[nhdsZ q.x] (r).raw H d w := by
  apply (b.formula h hw d).trans
  filter_upwards [(LimZ.id.cont (b.hol_raw h d w).contAtZ).high 0] with y hy
  have hu := cap_high hy 1 zero_lt_one
  have hl := cap_high hy.neg 1 zero_lt_one
  rw [map_one] at hu hl
  obtain ⟨lo,hi⟩ := b.raw_range h hw hv
  exact scaleClip_eq ⟨by linarith only [lo,hl], by linarith only [hi,hu]⟩

theorem active_hol : HolAt (value c X d w) q.x :=
  (b.hol_raw h d w).congr (b.active h hw hv).symm

/-- Interpret as one of the tested slopes (`α = 0`
when using the wide denominator). -/
theorem active_dif (τ : KV 4) :
    ∃ α ∈ heights, difZ (value c X d w) q.x (0,τ) =
      (r).slope d α q.x τ / (r).cost H d w q.x := by
  rw [difZ_congr (b.active h hw hv), b.dif_raw h]
  by_cases hb : (r).broad w
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [b.slope_eq h, Reply.cost_broad hb, difZ_const, mul_zero, zero_mul]
  · refine ⟨(r).D d q.x / (r).cost H d w q.x, ?_, ?_⟩
    · obtain ⟨lo,hi⟩ := b.raw_range h hw hv
      unfold Reply.raw at lo hi
      exact ⟨by linarith only [lo], by linarith only [hi]⟩
    · rw [b.slope_eq h, Reply.cost_basic hb]

end Brass

end

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Grain] [Peaks] [PiecerAll] [Loom] [Iron]

/-- Working conditions in all valid eras. -/
class Ferrule : Prop where
  brass [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Brass e.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc
