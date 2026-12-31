module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetMarch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetLeap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetFerrule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Relay acquisition guarantees

Here we prove `Bank` and `Silver` from the single-layer
obligations and basic geometry.

* **Preparation** (in `Ferrule`): guards, replies, acquisition progress.
* **Protection.** We use also pairwise sleeve obligations to
  get acquisition maintenance on relay pencils.
* **Comparison.** We apply single-layer comparisons to get
  zone comparison across different runs.

The main argument is protection: `Brass.propagate`. Suppose
there's a loss when walking on the pencil. Create a last-drop
contact. Extracting which sleeve is responsible, we inspect
the pair of sleeves and show in each case why there can't be
such a drop.

See ADS `rgeo`, especially on contacts; `rattach` on how this
fits into the controller.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc

set_option autoImplicit false

noncomputable section

/-!
# Protecting acquisition along relay walks

We want to cause no losses by walking on a pencil: if the score
is low at an endpoint, we want it low throughout the preceding
part of the walk. (Or: starting with the score high enough, we
won't get to low scores.)

A single argument handles through scores and zone membership.
Imagine a drop from high enough to low; find a point where there's
a definite loss ahead and the score now drops strictly and never
recovers. Extend that contact to a slot realizing the through
score. On the rest of the segment we're never buried and can test
that slot or any other active one.

* The contact can't be on the slot we're walking on — such a
  contact would persist to within infinitesimals.
* But most other slots have a strict entry property at such a
  contact (slope test).
* When walking a slot *later* than the exposure rank, we also
  allow for rescue by a third slot (as at the bridge intake).
* For one grazing interaction at the pole we use instead the
  special check on the segment.

This gives the outstanding movement terms in `Gold`. Thus the
invoice tests `Rich` let us conclude `Gold` (together with the
score formulas and basic properties of their safeguards).
-/

section
open ZoomCalc
open Room (Pin)
open Room.Zones (capped)

variable [Zoom]

theorem slope_nonpos {f : K → K} {t u z : K} (htu : t < u)
    (h : ∀ s ∈ Set.Ioc t u, f s ≤ f t)
    (d : HasDifZ f t 1 z) : z ≤ 0 := by
  by_contra! hz
  obtain ⟨p, hp⟩ := exists_low hz.ne'
  obtain ⟨q,hq⟩ := eventually_puncturedZ_zero_iff.mp (d.limZ.high p)
  let a := min (mon q) (u - t)
  have ha : 0 < a := lt_min (mon_pos _) (sub_pos.mpr htu)
  have qa := (Price.mon q).of_le ha.le (min_le_left ..)
  have e := (hq a qa ha.ne').abs_lt hp
  rw [abs_of_pos hz, abs_lt, smul_eq_mul, smul_eq_mul, mul_one] at e
  have s := h (t+a) ⟨lt_add_of_pos_right _ ha, by
    exact le_sub_iff_add_le'.mp (min_le_right ..)⟩
  have l := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) (sub_nonpos.mpr s)
  linarith only [l,e.1]

theorem leap_cap [GenericTheory] [IntegrationTheory] {f : K → K} {a : ℝ}
    {s u} (ha : a ∈ fees) (hsu : s ≤ u) (hf : LiftsOn f (Set.Icc s u))
    (hs : ¬capped (f s) a) (hu : capped (f u) a) :
    ∃ t ∈ Set.Ico s u, f t ∈ till ∧
      ¬capped (f t - f u) 0 ∧ ∀ r ∈ Set.Ioc t u, f r < f t := by
  unfold capped at hs
  push Not at hs
  obtain ⟨b,hb,hs⟩ := hs
  obtain ⟨l,hl,hld⟩ := exists_between
    (lt_min hb (ha.2.trans_lt (by norm_num : (17.6:ℝ) < 18)))
  have above := K.real_strictMono.monotone (min_le_left b 18)
  obtain ⟨t,ht,⟨lo,hi⟩,drop⟩ := lastLeap hsu hf (K.real_strictMono hld)
    (above.trans hs.le) (hu l hl)
  have l18 : -18 ≤ l := le_trans (by norm_num) (ha.1.trans hl.le)
  refine ⟨t,ht,⟨?_,?_⟩,fun h => lo.not_ge (cap_raise hu h l hl),drop⟩
  · simpa only [map_neg, map_ofNat] using (K.real_strictMono.monotone l18).trans lo.le
  · simpa only [map_ofNat] using hi.trans (K.real_strictMono.monotone (min_le_right ..))

/-! ## The bad contact -/

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron] [Loom]

def measureSlot (c : Coupon) (b : Bool) (w : Walk) (Y : Token) (s : K) :=
  value c Y false b (w.trace s)

def question (b : Bool) (w : Walk) (j : ℤ) (s : K) :=
  testProbe j false b (w.trace s)

def total (c : Coupon) (b : Bool) (w : Walk) (j : ℤ) (s : K) :=
  cost c j false b (w.trace s)

/-- A loss ahead strictly below the current score. `X` the
moving slot, `Y` a slot realizing the current score. -/
structure Drop (c : Coupon) (X Y : Token) (b : Bool)
    (w : Walk) (j : ℤ) (t u : K) : Prop where
  brass : Brass c
  step : Step c X w
  swing : w.swing ∨ j = 9
  wide : b → w.swing ∧ (X.role = .bridge ∨ X.role = .wall)
  lt : t < u
  span : Set.Icc t u ⊆ w.span
  domain {s} : s ∈ Set.Icc t u → Domain c (question b w j s)
  start : total c b w j t ∈ till
  strict {s} : s ∈ Set.Ioc t u → total c b w j s < total c b w j t
  loss : ¬capped (total c b w j t - total c b w j u) 0
  valid : Y.Valid
  rank : Y.rank ≤ j
  eq : measureSlot c b w Y t = total c b w j t

theorem Brass.lifts_trace {c : Coupon} (B : Brass c)
    {X w} (hw : Step c X w) {S} (hS : S ⊆ w.span) :
    LiftsOn w.trace S :=
  .pair (.const _) (((B.slot hw.valid).walk hw).regular.mono hS)

namespace Drop

variable {c : Coupon} {X Y Z : Token} {w : Walk} {j : ℤ} {s t u : K}

section
variable {b : Bool} (d : Drop c X Y b w j t u)
include d

local notation "M" => measureSlot c b w
local notation "Q" => question b w j
local notation "T" => total c b w j

theorem left : t ∈ Set.Icc t u := ⟨le_rfl,d.lt.le⟩
theorem right : u ∈ Set.Icc t u := ⟨d.lt.le,le_rfl⟩

theorem walks : Walks c X w := (d.brass.slot d.step.valid).walk d.step

theorem here : M Y t ∈ till := d.eq.symm ▸ d.start

theorem max (hs : s ∈ Set.Icc t u) : T s ≤ M Y t := by
  rw [d.eq]
  rcases hs.1.eq_or_lt with rfl | l
  · exact le_rfl
  · exact (d.strict ⟨l,hs.2⟩).le

theorem exposed (hs : s ∈ Set.Icc t u) : T s ≤ 18 :=
  (d.max hs).trans d.here.2

theorem dominated (hZ : Z.Valid) (hr : Z.rank ≤ j) (hs : s ∈ Set.Icc t u) :
    M Z s ≤ T s :=
  value_le_cost (d.exposed hs) hZ hr

theorem anchor (hs : s ∈ Set.Icc t u) : Anchor c (Q s) :=
  d.brass.anchor (d.domain hs) (d.exposed hs)

theorem elig (hs : s ∈ Set.Icc t u) : eligible c (Q s) b :=
  (d.domain hs).wide

theorem due : Due c (Q t) Y :=
  (d.anchor d.left).due_val d.valid d.rank (d.elig d.left)
    (le_trans (by norm_num) d.here.1)

theorem slot_loss (hZ : Z.Valid) (hr : Z.rank ≤ j) :
    ¬capped (M Y t - M Z u) 0 := by
  rw [d.eq]
  exact fun h => d.loss (cap_le (sub_le_sub le_rfl (d.dominated hZ hr d.right)) h)

/-! ## The walking slot -/

theorem on_walk (hr : X.rank ≤ j) (hs : s ∈ Set.Icc t u) :
    On c X w (Q s) s :=
  ⟨d.anchor hs,hr,rfl,d.swing,d.wide,rfl,d.span hs⟩

theorem due_own (hr : X.rank ≤ j) (hs : s ∈ Set.Icc t u) :
    Due c (Q s) X :=
  ⟨d.step.valid,hr,d.anchor hs,d.walks.scan (d.on_walk hr hs)⟩

theorem own_normal (hr : X.rank ≤ j) (hs : s ∈ Set.Icc t u) :
    M X s = value c X false false (Q s).x := by
  refine d.brass.normal_val (d.due_own hr hs) (d.elig hs) (fun hb => ?_) _
  rcases (d.wide hb).2 with h|h <;> rw [h] <;> decide

theorem ne : X ≠ Y := by
  rintro rfl
  obtain ⟨z,hz⟩ := d.walks.wafer
  apply d.slot_loss d.valid d.rank
  rw [d.own_normal d.rank d.left, d.own_normal d.rank d.right]
  exact cap_high ((hz (d.on_walk d.rank d.left)).sub_trans
    (hz (d.on_walk d.rank d.right)).sub_symm)

/-! ## Grazing exception -/

theorem test : PairTest c X Y :=
  d.brass.pair d.step.valid d.valid d.ne

theorem no_graze (hp : X.role = .pole) (hw : Y.role = .wall) : False := by
  cases b
  case true =>
    have := (d.wide rfl).2
    rw [hp] at this
    contradiction
  have hu : u ∈ Set.Icc t w.length := ⟨d.lt.le,(d.span d.right).2⟩
  obtain ⟨Z,hZ,hr,h⟩ := d.test.concession hp hw d.step d.swing t
    (d.span d.left) d.due d.here u hu (by
      intro s hs
      refine ⟨d.anchor hs, fun Z hZ hr => ?_⟩
      have l := d.dominated hZ hr hs
      exact ⟨l.trans (d.max hs), fun hts =>
        l.trans_lt ((d.strict ⟨hts,hs.2⟩).trans_eq d.eq.symm)⟩)
  exact d.slot_loss hZ hr h

/-! ## Derivative along the walk -/

variable [ArcTheory]

theorem dif (hs : s ∈ Set.Icc t u) (dueZ : Due c (Q s) Z)
    (hv : M Z s ∈ Set.Icc (-57) 18) :
    let r := reply c Z (Q s)
    ∃ α ∈ heights, HasDifZ (M Z) s 1
      (r.slope false α (Q s).x (w.velocity s) / r.cost c.y.hall false b (Q s).x) := by
  have dt : HasDifZ w.trace s 1 (0,w.velocity s) :=
    .pair (.const _) ((d.walks.hol (d.span hs)).hasDifZ _)
  obtain ⟨α,h,e⟩ := d.brass.active_dif dueZ (d.elig hs) hv (w.velocity s)
  exact ⟨α,h,(dt.comp (d.brass.active_hol dueZ (d.elig hs) hv)).congr_value e⟩

theorem not_inward :
    ∃ α ∈ heights, (reply c Y (Q t)).slope false α (Q t).x (w.velocity t) ≤ 0 := by
  obtain ⟨α,h,dm⟩ := d.dif d.left d.due
    ⟨le_trans (by norm_num) d.here.1, d.here.2⟩
  have nonpos := slope_nonpos d.lt (fun s hs =>
    let hsu := Set.Ioc_subset_Icc_self hs
    (d.dominated d.valid d.rank hsu).trans (d.max hsu)) dm
  rw [div_le_iff₀ (d.brass.cost_pos d.due ..), zero_mul] at nonpos
  exact ⟨α,h,nonpos⟩

/-- If the walking slot is within the exposure rank,
we actually have the pair of activations for this question
and the strict inward test. -/
theorem late : j < X.rank := by
  by_contra! hr
  obtain ⟨a,ha,-,tan⟩ := d.walks.tangent (d.on_walk hr d.left)
  obtain ⟨α,h,nonpos⟩ := d.not_inward
  have pos := (d.test.cross (d.due_own hr d.left) d.due).strict false d.no_graze tan h
  rw [d.brass.slope_smul d.due] at pos
  exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos ha.le nonpos)

theorem narrow : b = false := by
  by_contra! hb
  have e : j = 9 := (d.elig d.left (by simpa using hb)).2.1
  exact (d.late.trans_le X.rank_mem.2).ne e

end

/-! ## The late-slot case and rescue -/

section

variable (d : Drop c X Y false w j t u)
include d

local notation "M" => measureSlot c false w
local notation "Q" => question false w j

theorem ceiling (hZ : Z.Valid) (hr : Z.rank ≤ j) (hs : s ∈ Set.Icc t u) :
    M Z s ≤ 18 :=
  (d.dominated hZ hr hs).trans (d.exposed hs)

variable [ArcTheory]

theorem rescue : Rescue c w j t Y := by
  have sw := d.swing.resolve_right (d.late.trans_le X.rank_mem.2).ne
  apply (d.test.ahead d.no_graze d.step sw d.late t (d.span d.left)
    d.due d.here).resolve_left
  intro h
  obtain ⟨α,hα,nonpos⟩ := d.not_inward
  exact (h α hα).not_ge <| div_nonpos_of_nonpos_of_nonneg nonpos (d.brass.pos d.due false).le

variable [IntegrationTheory] [GenericTheory]

/-- Lower bound from a rate check at active values in the slot. -/
theorem bound {k l : K} (hZ : Z.Valid) (hr : Z.rank ≤ j)
    (hl : -57 ≤ l) (ht : l < M Z t) (hu : l < M Z t + k * (u-t))
    (h : ∀ s ∈ Set.Icc t u, M Z s ∈ Set.Icc l 18 → ∀ α ∈ heights, k ≤ alongRate c w j s Z α) :
    M Z t + k * (u-t) ≤ M Z u := by
  have lift : LiftsOn (M Z) (Set.Icc t u) :=
    ((d.brass.slot hZ).value_lifts ..).comp
      (d.brass.lifts_trace d.step d.span) (fun _ _ => trivial)
  refine barrierLower d.lt.le lift ht hu fun s hsu lo => ?_
  have hs := Set.Ioo_subset_Icc_self hsu
  have dueZ : Due c (Q s) Z := (d.anchor hs).due_val hZ hr (d.elig hs)
    (le_trans (by norm_num) (hl.trans lo))
  have hi := d.ceiling hZ hr hs
  obtain ⟨α,hα,dif⟩ := d.dif hs dueZ ⟨hl.trans lo,hi⟩
  rw [Reply.cost_false] at dif
  exact ⟨_,h s hs ⟨lo,hi⟩ α hα,dif⟩

theorem rescued : False := by
  obtain ⟨Z,fast,slow,hZ,hr,hstart,hfast,-,hratio,h⟩ := d.rescue
  change -56 ≤ M Z t at hstart
  have sub : Set.Icc t u ⊆ Set.Icc t w.length :=
    Set.Icc_subset_Icc le_rfl (d.span d.right).2
  have short : Price 0 (fast * (u-t)) := by
    have ht : -57 < M Z t := lt_of_lt_of_le (by norm_num) hstart
    have nn := (mul_pos hfast (sub_pos.mpr d.lt)).le
    have gain := d.bound hZ hr le_rfl ht (ht.trans_le (le_add_of_nonneg_right nn))
      (fun s hs => (h s (sub hs) (d.anchor hs)).1)
    exact (Price.real 74).of_le nn (by
      rw [map_ofNat]
      linarith only [d.ceiling hZ hr d.right, gain, hstart])
  have tiny := hratio.mul_price short
  rw [add_zero, ← mul_assoc, div_mul_cancel₀ _ hfast.ne'] at tiny
  have cap := cap_high tiny
  have safe : -19 < M Y t + -slow * (u-t) := by
    have lt : slow * (u-t) < 1 := by
      simpa only [map_one] using cap_lt_real cap zero_lt_one
    linarith only [d.here.1,lt]
  have loss := d.bound d.valid d.rank (by norm_num)
    (lt_of_lt_of_le (by norm_num) d.here.1) safe
    (fun s hs => (h s (sub hs) (d.anchor hs)).2)
  exact d.slot_loss d.valid d.rank (cap_le (by linarith only [loss]) cap)

end

theorem impossible [ArcTheory] [IntegrationTheory] [GenericTheory]
    {b} (d : Drop c X Y b w j t u) : False := by
  rw [d.narrow] at d
  exact d.rescued

end Drop

/-! ## Creating the bad contact from a putative loss -/

namespace Brass

variable [ArcTheory] [IntegrationTheory] [GenericTheory]
variable {c : Coupon} (B : Brass c)
variable {X : Token} {w : Walk} {a : ℝ} {j : ℤ}
include B

/-- Single argument to propagate a halo sublevel set backwards,
for any lifted score that in its low range actually agrees with
the cost and is in our test domain. -/
theorem propagate {s u b} (hw : Step c X w) (swing : w.swing ∨ j = 9)
    (wide : b = true → w.swing ∧ (X.role = .bridge ∨ X.role = .wall))
    (ha : a ∈ fees) (hs : s ∈ w.span) (hu : u ∈ Set.Icc s w.length)
    {f : Pin → K} (hf : Lifts f)
    (test : ∀ t ∈ Set.Icc s u, f (w.trace t) ≤ 18 →
      f (w.trace t) = cost c j false b (w.trace t) ∧
      Domain c (testProbe j false b (w.trace t)))
    (endcap : capped (f (w.trace u)) a) :
    capped (f (w.trace s)) a := by
  by_contra bad
  have span : Set.Icc s u ⊆ w.span := Set.Icc_subset_Icc hs.1 hu.2
  obtain ⟨t,ht,start,loss,strict⟩ := leap_cap ha hu.1
    (hf.comp (B.lifts_trace hw span) fun _ _ => trivial) bad endcap
  have st := test t ⟨ht.1,ht.2.le⟩ start.2
  have sub : Set.Icc t u ⊆ Set.Icc s u := Set.Icc_subset_Icc ht.1 le_rfl
  have ok (r : K) (hr : r ∈ Set.Ioc t u) :=
    test r (sub (Set.Ioc_subset_Icc_self hr)) ((strict r hr).le.trans start.2)
  rw [st.1] at start loss
  rw [(ok u ⟨ht.2,le_rfl⟩).1] at loss
  obtain ⟨Y,hY,hrank,eq⟩ := attains_cost start
  have d : Drop c X Y b w j t u := {
    brass := B
    step := hw
    swing := swing
    wide := wide
    lt := ht.2
    span := sub.trans span
    domain := by
      intro r hr
      rcases hr.1.eq_or_lt with rfl|l
      · exact st.2
      · exact (ok r ⟨l,hr.2⟩).2
    start := start
    strict := fun {r} hr => (ok r hr).1.symm.trans_lt ((strict r hr).trans_eq st.1)
    loss := loss
    valid := hY
    rank := hrank
    eq := eq }
  exact d.impossible

/-! ## Applying propagation -/

theorem movement (hw : Step c X w) (sw : w.swing) (ha : a ∈ fees) (hj : 4 ≤ j) :
    w.keeps (low c.y j a) := by
  change w.keeps (low (c.day false) j a)
  rw [← B.low_trim]
  have h4 : 4 ≤ min j 9 := le_min hj (by decide)
  intro s hs u hu
  rw [B.low_floor ha h4, B.low_floor ha h4]
  refine B.propagate (b := false) (j := min j 9) hw (.inl sw)
    (fun h => Bool.noConfusion h) ha hs hu (B.lifts_floorScore ..) (fun _ _ ht => ?_)
  have g := B.floor_good h4 ht
  exact ⟨g.1, short_domain g.2 ⟨le_trans (by decide) h4, min_le_right ..⟩⟩

theorem movement_zone {P : Panel} (hw : Step c X w) (ha : a ∈ fees)
    (wide : P = .wide → w.swing ∧ (X.role = .bridge ∨ X.role = .wall)) :
    w.keeps (zone c.y P a) := by
  change w.keeps (zone (c.day false) P a)
  intro s hs u hu
  rw [B.zone_iff ha, B.zone_iff ha]
  refine B.propagate hw (.inr rfl) (fun h => wide (beq_iff_eq.mp h)) ha hs hu
    (B.lifts_sideScore ..) (fun _ _ ht => ?_)
  obtain ⟨g,hf,hside,-⟩ := B.side_good ht
  exact ⟨g,B.ground.zone_domain hf hside⟩

/-- All guarantees, including near-mouth propagation at rank three. -/
theorem gold : Gold c where
  through := B.through
  anchor := B.anchor_fee ⟨by norm_num, le_rfl⟩
  zone _ _ _ := B.zone_cost
  clear := B.clear
  nest := B.nest
  advance := B.advance
  advance_zone := B.advance_zone
  movement := B.movement
  movement_zone := B.movement_zone
  rim := by
    intro a X w hw sw ha t ht u hu h
    have eq s : (page c.y w.v).through 3 (w.run s) = cost c 3 false false (w.trace s) :=
      B.through 3 false (w.trace s)
    rw [eq,eq]
    exact B.propagate (b := false) (j := 3) hw (.inl sw)
      (fun e => Bool.noConfusion e) ha ht hu (B.lifts_cost ..)
      (fun s hs _ => ⟨rfl,rim_domain (h s hs)⟩)
  dark := B.dark
  dark_wide := B.dark_wide

end Brass

end

section
open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Grain] [Peaks] [PiecerAll] [Loom] [Iron]

public theorem makeBank [Ferrule] [ArcTheory] [IntegrationTheory] [GenericTheory] : Bank where
  gold hp he := (Ferrule.brass hp he).gold

end

/-!
# Zone comparison from the single layer tests

Under the premise of the comparison, we have a mask common
to two ensembles. Think of this as a zone we have already
obtained, for a particular year, and of the two ensembles as
two different runs of the zone construction.

* In either ensemble, advancing by a year can only tighten
  the zone (in a strong sense). So to compare even the new zone
  **score** (in a range), it suffices to ask for identifying
  individual slot scores on the common mask.
* The mask is secure `SwoopSecure` for **both** days. Thus
  also the `Take.Tip` matching tests need only work there.
-/

section
open ZoomCalc Wallet Stage Silo
open Room.Zones (capped)

section

variable [Zoom]

/-! ## Comparing scores -/

theorem prune_iff {x t : K} (ht : t ∈ Set.Ico (-12) 12) :
    prune x ≤ t ↔ x ≤ t := by
  rw [prune, max_le_iff, and_iff_right ht.1, min_le_iff, or_iff_right ht.2.not_ge]

theorem prune_le {x y : K}
    (h : ∀ t ∈ Set.Ico (-12) 12, y ≤ t → x ≤ t) :
    prune x ≤ prune y := by
  rcases lt_or_ge (prune y) 12 with l|l
  · have ht : prune y ∈ Set.Ico (-12) 12 := ⟨le_max_left .., l⟩
    exact (prune_iff ht).mpr (h _ ht ((prune_iff ht).mp le_rfl))
  · exact le_trans (max_le (by norm_num) (min_le_left ..)) l

variable [Request] [Design] [Forecast] [Block] [PiecerAll] [Grain] [Peaks] [Loom]
variable {m n : Coupon} {v w : K} {P : Panel} {a : ℝ}

theorem reading (D : Display m) {x t} (ht : t ∈ till) (hp : P ≠ .wide) :
    gauge m.z v P x ≤ t ↔ tax m.y.hall P x ≤ t ∧ water m.y.hall x ≤ t ∧
      ∀ X : Token, X.Valid → X.rank ≤ 9 → value m X true false (v,x) ≤ t := by
  change P.read (page (m.day true) (v,x).1) (v,x).2 ≤ _ ↔ _
  rw [D.panel, clip_le_iff ht, sideScore, floorScore,
    show (P == .wide) = false from beq_eq_false_iff_ne.mpr hp,
    max_le_iff, max_le_iff, cost_le_iff ht, and_comm, and_comm (b := water _ _ ≤ _)]

variable [Iron]

theorem on_mask (g : Gold m) (pair : m.pair) (hp : P ≠ .wide) (ha : -9 ≤ a)
    {x} (hx : gauge m.z v P x ≤ 12) :
    x ∈ mask m.y v P a := by
  have nx : (v,x) ∈ zone m.z P 12 := by
    intro t ht
    exact hx.trans (by simpa only [map_ofNat] using K.real_strictMono.monotone ht.le)
  have here := g.advance_zone P pair ⟨by norm_num, by norm_num⟩ nx
  rw [ite_eq_right hp] at here
  exact capped.mono here (le_trans (by norm_num) ha)

theorem score_le (D : Display m) (E : Display n) (g : Gold n)
    (s : Silvering m n v w P a) (pair : m.pair) (T : ∀ r, Test m n v w P a r) (x) :
    prune (gauge m.z v P x) ≤ prune (gauge n.z w P x) := by
  apply prune_le
  intro t ht h
  have tick : t ∈ till := ⟨le_trans (by norm_num) ht.1, ht.2.le.trans (by norm_num)⟩
  have npair : n.pair := s.pair ▸ pair
  have mem : x ∈ mask m.y v P a := by
    rw [s.match_]
    exact on_mask g npair s.panel s.level.1 (h.trans ht.2.le)
  have eq : m.y.hall = n.y.hall := congrArg Ticket.hall (s.ticket false)
  obtain ⟨l,b,vn⟩ := (reading E tick s.panel).mp h
  rw [reading D tick s.panel, eq]
  refine ⟨l,b,fun X hX hr => ?_⟩
  rcases le_total (value m X true false (v,x)) (-12) with z|z
  · exact z.trans ht.1
  · exact (prune_iff ht).mp <|
      ((T X.role).slot pair rfl hX mem z).trans ((prune_iff ht).mpr (vn X hX hr))

/-! ## Security -/

theorem secure (g : Glaze m v P a) {A : Take} {d} (h : A.Scope m d) :
    SwoopSecure (mask m.y v P a) (A.stave v) := by
  apply h.secure
  intro _ w hw _ _ hv he
  exact g.back hw hv he 0 ⟨le_rfl, hw.length.le⟩

end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]

theorem yearly [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p : Province} {e : Ensemble} (he : e.OK p) (d) :
    e.coupon.y.slip.x * c 92 ≤ (e.coupon.day d).slip.year.B0 := by
  have x : e.coupon.y.slip.x ≤ (e.coupon.day d).slip.x := by
    cases d
    · exact le_rfl
    change e.y.b.slip.x ≤ e.z.b.slip.x
    by_cases h : e.pair
    · rw [he.y.edition.slip, he.z.edition.slip, (he.pair h).1, (he.pair h).2.1]
      exact Desk.xw_strictMono.monotone (by decide : (0 : ℤ) ≤ 1)
    · rw [he.solo (by simpa using h)]
  have hc : c 92 ≤ c 100 :=
    (Slot.lt_step _).le.trans (c_step (by decide) (by decide) (by decide))
  exact mul_le_mul x (by exact_mod_cast hc) (by positivity) (Slip.pos _).le

variable [PiecerAll] [Rider] [Grain] [Peaks] [Loom] [Iron]
variable [Press] [Head] [Harmony] [Film] [Treasury]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {e f : Ensemble} {v w : K} {P : Panel} {a : ℝ}

theorem reflection (hp : p.OK) (he : e.OK p) (hf : f.OK p)
    (ge : Glaze e.coupon v P a) (gf : Glaze f.coupon w P a)
    (s : Silvering e.coupon f.coupon v w P a)
    (T : ∀ r, Test e.coupon f.coupon v w P a r)
    (U : ∀ r, Test f.coupon e.coupon w v P a r)
    (d) :
    reflectHere (e.coupon.day d) (f.coupon.day d) v w (mask e.coupon.y v P a) := by
  intro k k' cell hc _
  apply localFace hp (daily he d) (daily hf d) (s.ticket d) hc
  · exact fun _ hx _ hy => ge.wide ((mem_disc.mp hy).price.mono (yearly he d)) hx
  · intro A B hA hB same ea eb _ _ _ _
    refine ⟨secure ge (Take.scope hp he hA.plays ea), ?_,
      (T A.role).tip d rfl same ea eb hA.plays, ?_⟩
    · rw [s.match_]
      exact secure gf (Take.scope hp hf hB.plays eb)
    · rw [s.match_]
      have also : B.Same A := ⟨same.role.symm, same.color.symm, same.ticket.symm⟩
      exact (U B.role).tip d rfl also eb ea hB.plays

end

variable [Facia] [HarmonyLoom] [Bank]
variable [RimSilver] [FlySilver] [ArcSilver] [BridgeSilver] [MateSilver] [WallSilver] [PoleSilver]

public theorem makeSilver [Lock] : Silver where
  mirrors := by
    have test (r) : Refines r :=
      match r with
      | .rim => RimSilver.refines
      | .fly => FlySilver.refines
      | .arc => ArcSilver.refines
      | .bridge => BridgeSilver.refines
      | .mate => MateSilver.refines
      | .wall => WallSilver.refines
      | .pole => PoleSilver.refines
    intro _ _ _ _ p e f v w P a hp he hf s
    have T := fun r => test r hp he hf s
    have U := fun r => test r hp hf he s.symm
    have ge := Bank.gold hp he
    have gf := Bank.gold hp hf
    exact {
      face := reflection hp he hf
        (ge.silverGlaze (Lock.frame hp he.y) s) (gf.silverGlaze (Lock.frame hp hf.y) s.symm)
        s T U
      score := fun x pair => le_antisymm
        (score_le (displayed he) (displayed hf) gf s pair T x)
        (score_le (displayed hf) (displayed he) ge s.symm (s.pair ▸ pair) U x) }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Zinc.makeBank
  SmoothBranching.ADS.Ext.Relay.Zinc.makeSilver

/-! ## Starting the calculation -/

section
open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Grain] [Margin] [ExtraSmall]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista]
  [T.Bridge.Outlook] [Bell] [Geod.RoundTheory] [Rider] [Province.Trust]

variable [Peaks] [Peaks.OK] [AxK.Theory]

theorem grounded [AlmanacTables] [Zoom] [Desk] [Calendar]
    {p' : Province} (hp : p'.OK) : Ground p'.hall := by
  have tiny : p'.hall.d ≤ p ^ 30 / 1000 := by
    have ht := K.real_strictMono.monotone ExtraSmall.tiny
    rw [map_div₀, map_pow, map_ofNat] at ht
    exact hp.margin.trans ht
  have clean (j : ℕ) (hj : 1 ≤ j) : p'.hall.d ^ j ≤ p'.hall.d := by
    have hd := hp.depot.d_small.trans (by norm_num : (1e-100 : K) ≤ 1)
    simpa only [pow_one] using pow_le_pow_of_le_one hp.depot.d_pos.le hd hj
  have cost : gamma p'.hall ≤ p'.hall.d := clean _ (by price [])
  have near := clean (s 271.7) (by price [])
  refine {
    pos := hp.depot.d_pos
    thick := by linarith only [cost, tiny, hp.depot.d_pos]
    gap := fun x => ?_
    level := (hp.conditions.margin Calendar.today).lifts_level
    radius := ?_
    cut := Wallet.lifts_cut }
  · have h : cut x ≤ peak x - p ^ 30 := Wallet.cut_le _
    linarith only [cost, tiny, hp.depot.d_pos, h, near]
  · have l : Lifts (Hall.radius (F := K)) := ⟨_, AxK.model_srad⟩
    exact (l.sub (.const _)).div (.const _) fun _ _ => hp.conditions.coins.s.ne_zero

variable [PiecerAll] [Loom] [Iron] [Facia] [HarmonyLoom]

public theorem makeFerrule [Treasury] : Ferrule where
  brass := by
    intro _ _ _ _ p e hp he
    have g : Ground e.y.b.hall := by rw [he.y.hall]; exact grounded hp
    exact ⟨Treasury.rich hp he, displayed he, g⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Zinc.makeFerrule

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc
