module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeMarket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetLeap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeRamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetSlipway
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSaint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Horizontal and pencil crossings; comparisons

For a sweep at one panel (`Range.Market`) we verify the needed Face
and chord conditions, transport cold subsets and compare motions. Finally we compare to the vane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KSolve

/-!
## The corridors are clear

Move a single point up (or down, in the trough case), staying in
a `Corridor`. The zone cost cannot increase through a level,
by a relaxed first crossing argument: pick an active slot
at a crossing; it has strictly negative radial derivative
(in direction of travel). The same then applies to any
cold-owner test.

While still hot the depth drops at least at unit order; since
we start with controlled positive depth, we become cold in
affordable time. This constructs the needed chords.
-/

section

open ZoomCalc Room Room.Zones Room.CapStage Zinc AxK

section
variable [Zoom] {f : K → K} {a b t d : K}

private theorem poke {v : K} (h : HasDifZ f t v d) (hd : 0 < d) (hb : 0 < b) :
    ∃ e ∈ Set.Ioc 0 b, f t < f (t + e • v) := by
  obtain ⟨q, hq⟩ := exists_low hd.ne'
  obtain ⟨p, hp⟩ := eventually_puncturedZ_zero_iff.mp (h.limZ.high q)
  let e := min (mon p) b
  have he : 0 < e := lt_min (mon_pos p) hb
  refine ⟨e, ⟨he, min_le_right ..⟩, ?_⟩
  have small := (hp e ((Price.mon p).of_le he.le (min_le_left ..)) he.ne').abs_lt hq
  rw [abs_of_pos hd, smul_eq_mul] at small
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (inv_pos.mpr he).le
  ksolve [small]

theorem poke_right (h : HasDifZ f t 1 d) (hd : 0 < d) (hb : t < b) :
    ∃ v ∈ Set.Ioc t b, f t < f v := by
  obtain ⟨e, he, up⟩ := poke h hd (sub_pos.mpr hb)
  refine ⟨_, ?_, up⟩
  rw [smul_eq_mul, mul_one]
  exact ⟨by ksolve [he.1], by ksolve [he.2]⟩

theorem poke_left (h : HasDifZ f t 1 d) (hd : d < 0) (ha : a < t) :
    ∃ v ∈ Set.Ico a t, f t < f v := by
  obtain ⟨e, he, up⟩ := poke (h.dir_smul (-1)) (by simpa) (sub_pos.mpr ha)
  refine ⟨_, ?_, up⟩
  rw [smul_eq_mul, smul_eq_mul]
  exact ⟨by ksolve [he.2], by ksolve [he.1]⟩

abbrev lapse (r : ℝ) : Set K := Set.Icc (K.real r) (K.real (r+1))

variable {r : ℝ}

theorem lapse_fee {v : K} (hr : r ∈ levels) (hv : v ∈ lapse r) :
    v ∈ Set.Icc (-9) 11 := by
  constructor
  · apply le_trans _ hv.1
    simpa [map_ofNat] using K.real_strictMono.monotone hr.1
  · apply hv.2.trans
    have : r+1 ≤ 11 := by linarith only [hr.2]
    simpa [map_ofNat] using K.real_strictMono.monotone this

theorem lapse_temp {v : K} (hr : r ∈ mild) (hv : v ∈ lapse (r-50)) :
    v ∈ Set.Icc (-50) (-48) := by
  constructor
  · apply le_trans _ hv.1
    have : -50 ≤ r-50 := by linarith only [hr.1]
    simpa [map_ofNat] using K.real_strictMono.monotone this
  · apply hv.2.trans
    have : r-50+1 ≤ -48 := by linarith only [hr.2]
    simpa [map_ofNat] using K.real_strictMono.monotone this

variable [IntegrationTheory] [GenericTheory]

theorem fall_cross (hab : a ≤ b) (hf : LiftsOn f (Set.Icc a b))
    (ha : ¬capped (f a) r) (hb : capped (f b) r) :
    ∃ t ∈ Set.Ico a b, f t ∈ lapse r ∧ ∀ v ∈ Set.Ioc t b, f v < f t := by
  unfold capped at ha
  push Not at ha
  obtain ⟨s, hrs, high⟩ := ha
  obtain ⟨l, hrl, hl⟩ := exists_between (lt_min hrs (lt_add_one r))
  have top := (K.real_strictMono.monotone (min_le_left s (r+1))).trans high.le
  obtain ⟨t, ht, rng, last⟩ := lastLeap hab hf (K.real_strictMono hl) top (hb l hrl)
  exact ⟨t, ht, ⟨(K.real_strictMono hrl).le.trans rng.1.le,
    rng.2.trans (K.real_strictMono.monotone (min_le_right ..))⟩, last⟩

theorem rise_cross (hab : a ≤ b) (hf : LiftsOn f (Set.Icc a b))
    (ha : capped (f a) r) (hb : ¬capped (f b) r) :
    ∃ t ∈ Set.Ioc a b, f t ∈ lapse r ∧ ∀ v ∈ Set.Ico a t, f v < f t := by
  have rev : LiftsOn (fun t => f (-t)) (Set.Icc (-b) (-a)) :=
    hf.comp (.neg .id) fun _ h => ⟨le_neg.mpr h.2, neg_le.mpr h.1⟩
  obtain ⟨t, ht, rng, last⟩ := fall_cross (neg_le_neg hab) rev (r := r) (by simpa) (by simpa)
  refine ⟨-t, ⟨lt_neg.mpr ht.2, neg_le.mpr ht.1⟩, rng, fun v hv => ?_⟩
  simpa using last (-v) ⟨lt_neg.mpr hv.2, neg_le_neg hv.1⟩

end

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

variable {c : Coupon} {μ : K} {P : Panel} {x : Pin} {a t : ℝ} {b u v : K}
variable {d : Bool} {X : Token}
local notation "F" => c.face μ P
local notation "γ" => scroll c P x
local notation "V" => value c X
local notation "box" => (P == Panel.wide)

theorem Address.rate (A : Address c μ P x) (g : Due c (query P x) X)
    {w} (hw : w = false ∨ w = box) (hv : V d w x ∈ Set.Icc (-57) 18) (τ : KV 4) :
    HolAt (V d w) x ∧
    ∃ α ∈ heights, ∃ r : K, 0 < r ∧
      difZ (V d w) x (0, τ) = (panelReply c P x X).slope d α x τ / r := by
  have q := A.quote g
  obtain ⟨hol, rate⟩ := A.slope g (by rcases hw with rfl|rfl; simp; exact q.wide_valid) hv
  obtain ⟨α, hα, e⟩ := rate τ
  refine ⟨hol, α, hα, _, ?_, e⟩
  unfold Reply.cost
  split
  · exact q.gamma_pos
  · exact q.pos d

variable [ArcTheory]

private theorem negative (co : Corridor c P x b) (hu : u ∈ Set.Icc 0 b)
    (A : Address c μ P (γ u)) (X : Token) (h : X.Valid)
    (w) (hw : w = false ∨ w = box)
    (hv : value c X d w (γ u) ∈ Set.Icc (-57) 18) :
    ∃ z, z < 0 ∧ HasDifZ (fun v => value c X d w (γ v)) u 1 z := by
  have s := co.slope hu
  have anc := A.anchor s.lower_polar
  have high : -60 ≤ value c X d w (γ u) := by ksolve [hv.1]
  have g : Due c (query P (γ u)) X := by
    rcases hw with rfl|rfl
    · exact due_value anc h Quote.here high
    · exact due_panel anc h Quote.here high
  obtain ⟨hol, α, hα, r, hr, e⟩ := A.rate g hw hv (radial c (γ u))
  refine ⟨_, ?_, scroll_dif (co.step hu) hol⟩
  rw [e, ← mul_div_assoc]
  exact div_neg_of_neg_of_pos ((A.quote g).radial s.lower d hα).1 hr

structure Walkway (c : Coupon) (μ : K) (P : Panel) (a : ℝ) (x : Pin) (b : K) : Prop
    extends Register c μ P where
  path : Corridor c P x b
  level : a ∈ levels
  start : x ∈ zone c.y P a

variable [IntegrationTheory] [GenericTheory]

namespace Walkway

variable (l : Walkway c μ P a x b)
include l

local notation "C" => cost c 9 false box

private theorem budget (hu : u ∈ Set.Icc 0 b) : capped (C (γ u)) a := by
  by_contra h
  have start : capped (C (γ 0)) a := by
    rw [scroll_zero]
    exact ((l.gold.zone false _ _ (levels_fee l.level)).mp l.start).2.2
  obtain ⟨s, hs, e, first⟩ := rise_cross hu.1
    (scroll_lifts (l.lifts_cost _ _ _)) start h
  have z := lapse_fee l.level e
  have high : C (γ s) ≤ 18 := by ksolve [z.2]
  obtain ⟨X, hX, rk, top⟩ := l.attains ⟨by ksolve [z.1], high⟩
  have span : s ∈ Set.Icc 0 b := ⟨hs.1.le, hs.2.trans hu.2⟩
  have slope := l.path.slope span
  have A : Address c μ P (γ s) := by
    refine ⟨l.toRegister, (l.gold.zone false _ _ fee12).mpr
      ⟨slope.far l.toShelf, slope.side, fun r hr => ?_⟩⟩
    have gt := K.real_strictMono hr
    rw [map_ofNat] at gt
    ksolve [gt, z.2]
  obtain ⟨_, neg, df⟩ := negative l.path span A X hX box (.inr rfl)
    (d := false) (by rw [top]; exact ⟨by ksolve [z.1], high⟩)
  obtain ⟨v, hv, up⟩ := poke_left df neg hs.1
  rw [top] at up
  have strict := first v hv
  exact strict.not_ge (up.le.trans (l.le_cost (strict.le.trans high) hX rk))

theorem place (hu : u ∈ Set.Icc 0 b) : γ u ∈ zone c.y P a :=
  let s := l.path.slope hu
  (l.gold.zone false _ _ (levels_fee l.level)).mpr ⟨s.far l.toShelf, s.side, l.budget hu⟩

theorem at_point (hu : u ∈ Set.Icc 0 b) : Address c μ P (γ u) :=
  l.address l.level (l.place hu)

theorem cold_later (ht : t ∈ mild) (hu : 0 ≤ u) (le : u ≤ v) (hv : v ≤ b)
    (hc : capped (score c P d (γ u)) t) : capped (score c P d (γ v)) t := by
  have start := ((l.at_point ⟨hu, le.trans hv⟩).cold ht).mpr hc
  apply ((l.at_point ⟨hu.trans le, hv⟩).cold ht).mp
  intro X hX own
  by_contra bad
  obtain ⟨s, hs, e, first⟩ := rise_cross le
    (scroll_lifts ((l.rich.slot hX).value_lifts _ _)) (start X hX own) bad
  have z := lapse_temp ht e
  have span : s ∈ Set.Icc 0 b := ⟨hu.trans hs.1.le, hs.2.trans hv⟩
  obtain ⟨_, neg, df⟩ := negative l.path span (l.at_point span) X hX false (.inl rfl)
    (d := d) ⟨by ksolve [z.1], by ksolve [z.2]⟩
  obtain ⟨q, hq, up⟩ := poke_left df neg hs.1
  exact up.not_ge (first q hq).le

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem left : 0 ∈ Set.Icc 0 b := ⟨le_rfl, l.path.nonneg⟩

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem right : b ∈ Set.Icc 0 b := ⟨l.path.nonneg, le_rfl⟩

theorem arrive (ht : t ∈ mild) (hc : x ∈ (F).cold a t) : γ b ∈ (F).cold a t :=
  ⟨l.place l.right,
   l.cold_later (d := true) ht le_rfl l.path.nonneg le_rfl (by rw [scroll_zero]; exact hc.2)⟩

local notation "D" => depth c P true
local notation "S" => score c P true
local notation "dD" => fun s => bearing P * difZ D (γ s) (0, radial c (γ s))

theorem hot_earlier (hv : v ∈ Set.Icc 0 b)
    (hot : ¬capped (S (γ v)) 0.10) (hu : u ∈ Set.Icc 0 v) : γ u ∈ (F).hot a :=
  ⟨l.place ⟨hu.1, hu.2.trans hv.2⟩, fun hc =>
    hot (l.cold_later mild10 hu.1 hu.2 hv.2 hc)⟩

variable [AxK.Theory]

omit [IntegrationTheory] in
private theorem heat (hu : u ∈ Set.Icc 0 b) (hot : γ u ∈ (F).hot a) :
    Price (gain c P) (D (γ u)) ∧ Low 0 ((dD) u) ∧
    HasDifZ (fun s => D (γ s)) u 1 ((dD) u) := by
  obtain ⟨X, f⟩ := l.hot l.level hot
  exact ⟨f.price (f.warm_depth (d := true) mild10 hot.2).le, f.radial_derivative.2,
    scroll_dif (l.path.step hu) f.hol⟩

theorem price (hv : v ∈ Set.Icc 0 b)
    (hot : ¬capped (S (γ v)) 0.10) : Price (gain c P) v := by
  rcases hv.1.eq_or_lt with rfl|pos
  · exact .zero
  have h u (hu : u ∈ Set.Icc 0 v) :=
    l.heat ⟨hu.1, hu.2.trans hv.2⟩ (l.hot_earlier hv hot hu)
  obtain ⟨m, hm, e⟩ := mean_valueZ pos (scroll_lifts (l.lifts_depth true))
    (fun u hu => (h u ⟨hu.1.le, hu.2.le⟩).2.2)
  have δ := (h v ⟨hv.1, le_rfl⟩).1.sub (h 0 ⟨le_rfl, hv.1⟩).1
  rw [e, sub_zero] at δ
  have low := (h m ⟨hm.1.le, hm.2.le⟩).2.1
  have p := δ.div low
  rw [mul_div_cancel_left₀ _ low.ne_zero, sub_zero] at p
  exact p

theorem hop (trial' : b = trial c) (hot : x ∈ (F).hot a) :
    ∃ u ∈ Set.Icc 0 b, γ u ∈ (F).cold a 0.15 ∧ γ u ∈ (F).hot a := by
  by_cases h : capped (S x) 0.15
  · exact ⟨0, l.left, by rw [scroll_zero]; exact ⟨⟨hot.1, h⟩, hot⟩⟩
  have end_ : capped (S (γ b)) 0.10 := by
    by_contra hz
    exact l.trial_unaffordable P (trial' ▸ l.price l.right hz)
  have lo : (0.10 : ℝ) < 0.15 := by norm_num
  have hrs : K.real 0.15 ∈ Set.uIcc (S (γ 0)) (S (γ b)) := by
    rw [scroll_zero]
    refine Set.mem_uIcc.mpr (.inr ⟨end_ _ lo, le_of_not_gt fun hz => ?_⟩)
    exact h fun r hr => (hz.trans (K.real_strictMono hr)).le
  obtain ⟨u, hu, e⟩ := intermediate_valueZ (scroll_lifts (l.lifts_score true)) hrs
  rw [Set.uIcc_of_le l.path.nonneg] at hu
  have place := l.place hu
  refine ⟨u, hu, ⟨place, fun r hr => e.le.trans (K.real_strictMono hr).le⟩, place, ?_⟩
  obtain ⟨r, h₁, h₂⟩ := exists_between lo
  exact fun hc => (K.real_strictMono h₂).not_ge (e.ge.trans (hc r h₁))

end Walkway

section
omit [ArcTheory] [IntegrationTheory] [GenericTheory] [Block] [Grain] [Peaks]
  [PiecerAll] [Iron] [Loom] [Facia] [Press]

private theorem position : Radial.shifted x (v * (sprint c P * u)) = γ (v * u) := by
  rw [mul_left_comm]
  rfl

omit [Request] [Design] [Forecast]

private theorem track (hu : 0 ≤ u) (hv : v ∈ Set.Icc (0 : K) 1) :
    v*u ∈ Set.Icc 0 u :=
  ⟨mul_nonneg hv.1 hu, mul_le_of_le_one_left hu hv.2⟩

omit [Zoom]

theorem mild_threshold (ht : t ∈ thresholds) : t ∈ mild :=
  ⟨le_trans (by norm_num) ht.1, ht.2.trans (by norm_num)⟩

theorem mild15 : (0.15 : ℝ) ∈ mild := ⟨by norm_num, by norm_num⟩
theorem mild20 : (0.2 : ℝ) ∈ mild := ⟨by norm_num, by norm_num⟩

end

namespace Register

variable (r : Register c μ P)
include r

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
private theorem oriented (hu : 0 ≤ u) :
    0 ≤ bearing P * (sprint c P * u) := by
  rw [sprint, ← mul_assoc, ← mul_assoc]
  exact mul_nonneg (mul_nonneg (mul_self_nonneg _) r.spin_pos.le) hu

omit [ArcTheory] [IntegrationTheory] [GenericTheory] in
theorem length_price (p : Price (gain c P) u) : Price (F).len (sprint c P * u) := by
  change Price (length c P) _
  rw [length_eq]
  exact (r.price_sprint P).mul p

theorem chord [AxK.Theory] (ha : a ∈ levels) (hx : x ∈ (F).hot a) :
    (F).chord a x := by
  obtain ⟨X, f⟩ := r.hot ha hx
  have path := r.trial_corridor f.guard f.usable.side
  have l : Walkway c μ P a x (trial c) := ⟨r, path, ha, hx.1⟩
  obtain ⟨u, hu, cold, hot⟩ := l.hop rfl hx
  refine ⟨_, r.length_price (l.price hu hot.2), r.oriented hu.1, cold, fun v hv => ?_⟩
  rw [position]
  have seg := track hu.1 hv
  have seg' : v*u ∈ Set.Icc 0 (trial c) := ⟨seg.1, seg.2.trans hu.2⟩
  have d := r.trial_drift (path.step seg') seg'
  exact ⟨l.hot_earlier hu hot.2 seg,
    fun h => ⟨h.1, h.2.1, d.keep_crown r.toTiny h.2.2⟩⟩

theorem clear (ha : a ∈ levels) (ht : t ∈ mild)
    (hx : x ∈ (F).cold a t) (belt : Radial.Belt x)
    (hu : u ∈ Set.Icc (0 : K) 1)
    (hy : Radial.shifted x (bearing P * u) ∈ (F).zone a) :
    Radial.shifted x (bearing P * u) ∈ (F).cold a t := by
  refine ⟨hy, ?_⟩
  by_contra hot
  obtain ⟨X, f⟩ := (r.address ha hy).warm (d := true) ht hot
  have path := r.from_belt belt (r.address ha hx.1).safe_place.2.1 hu f.guard
  have l : Walkway c μ P a x _ := ⟨r, path, ha, hx.1⟩
  have hit := l.arrive ht hx
  rw [r.scroll_phys] at hit
  exact hot hit.2

variable [AxK.Theory]

omit [IntegrationTheory] in
private theorem fine {y} (hx : x ∈ (F).pocket 10) (hy : y ∈ disc (F).width x) :
    (F).near x y :=
  let h := (r.booth topLevel hx).std.fine (High.mono hy (Tiny.fine_Wx c))
  ⟨standard_pace.mp h.1, h.2⟩

omit [IntegrationTheory] in
theorem horizontal (hx : x ∈ (F).hot 10) (j) :
    |(F).normal x j - ray x.2 j| ≤ 1e-18 := by
  obtain ⟨X, f⟩ := r.hot topLevel hx
  exact (f.normal_face j).2

theorem ok : (F).OK where
  sigma := r.spin_pos
  sp := r.spin
  sigma_price := r.sigma
  pace := (r.fits P).pace
  length := (r.fits P).length
  width := (r.fits P).width
  μ := r.slow
  J := r.reckoned.palm_pos.le
  J_width := r.reckoned.palm_width
  mono _ _ _ _ le := zone_mono le
  stable _ ha _ hx := r.stable (levels_fee ha) hx
  pocket_small _ hx := pocket_small hx
  fine _ hx _ hy := r.fine hx hy
  contains_hot := by
    intro x hx
    obtain ⟨X, f⟩ := r.hot topLevel hx
    exact ⟨f.guard.pouch, f.exposed⟩
  keep _ ha _ hx _ k :=
    let b := r.booth ha hx
    ⟨(b.pays_fee k).pocket ha hx, b.std.exposures (d := true) (standard_pace.mpr k.1)⟩
  keepPalm _ ha x hx y k := by
    obtain rfl := hx.2.1
    have t := (r.booth ha hx.1).upgrade hx.2
    have p := t.payment (y := y) k.1 k.2
    exact ⟨⟨p.pocket ha hx.1, p.roost hx.2⟩, t.exposures (d := true) k.1⟩
  score_lifts := r.lifts_score true
  depth_lifts := r.lifts_depth true
  normal_lifts := (r.lifts_normal true).mono (Set.subset_univ _)
  depth _ hx := by
    obtain ⟨X, f⟩ := (r.address topLevel hx.1.1).capture (d := true) hx.2
    exact f.depth_face
  conormal _ hx j := by
    obtain ⟨X, f⟩ := r.hot topLevel hx
    exact (f.normal_face j).1
  chord _ ha _ hx := r.chord ha hx
  clear _ ht _ hx belt _ hu := r.clear topLevel (mild_threshold ht) hx belt hu

variable (age : c.y.slip.age = 0) (solo : c.pair = false) (hp : P.top)
include age solo hp

private theorem lit_clear (ha : a ∈ levels) (ht : t ∈ mild)
    (hx : x ∈ (F).cold a t)
    {y} (bx : belt 0.385 x.2) (by' : belt 0.385 y.2) (hv : y.1 = x.1)
    (ht' : High (s 295) (y.2 0 - x.2 0)) (hd : High (s 295) (ray y.2 - ray x.2))
    (hr : c.y.hall.R x.2 ≤ c.y.hall.R y.2 ∨ High (s 295) (c.y.hall.R y.2 - c.y.hall.R x.2)) :
    y ∈ (F).cold a t := by
  obtain ⟨b, path, gl⟩ := r.glow_path age bx by' hv ht' hd hr
    (top_iff.mp hp) (r.address ha hx.1).safe_place.2.1
  have l : Walkway c μ P a x b := ⟨r, path, ha, hx.1⟩
  have z := l.arrive ht hx
  have p := (l.at_point l.right).glow_payment hp age solo gl
  exact ⟨p.zone (levels_fee ha) z.1, p.keep_cold (d := true) ht z.2⟩

omit [IntegrationTheory] in
private theorem lit_step (ha : a ∈ levels) (hx : x ∈ (F).pocket a)
    {y} (k : (F).frame.pace x y) :
    y ∈ (F).pocket a ∧ (x ∈ (F).hot a → y ∈ (F).hot a) := by
  have B := r.booth ha hx
  have hy := (B.pays_fee (B.at_dawn age solo hp k)).pocket ha hx
  have B' := r.booth ha hy
  have k' := standard_pace.mp <| (grid_equivalence _ c μ).symm (standard_pace.mpr k)
  have p := B'.pays_fee (B'.at_dawn age solo hp k')
  exact ⟨hy, fun h => ⟨hy.1, fun hc => h.2 (p.keep_cold (d := true) mild10 hc)⟩⟩

end Register

variable [AxK.Theory]

/-- An affordable last hop delay, possibly zero.
Cold thereafter; hot up to the delay when it is positive. -/
private theorem Walkway.delay (l : Walkway c μ P a x (trial c)) :
    ∃ u ∈ Set.Icc 0 (trial c), Price (gain c .wide) u ∧
      (0 < u → ∀ v ∈ Set.Icc 0 u, γ v ∈ (F).hot a) ∧
      (∀ v ∈ Set.Icc u (trial c), γ v ∈ (F).cold a 0.2) := by
  by_cases h : capped ((F).score x) 0.10
  · refine ⟨0, l.left, .zero, fun h => (lt_irrefl _ h).elim, fun v hv =>
      ⟨l.place hv, l.cold_later (d := true) mild20 le_rfl hv.1 hv.2 ?_⟩⟩
    rw [scroll_zero]
    exact h.mono (by norm_num)
  obtain ⟨u, hu, cold, hot⟩ := l.hop rfl ⟨l.start, h⟩
  refine ⟨u, hu, (l.price hu hot.2).mono (l.gain_wide P),
    fun _ _ => l.hot_earlier hu hot.2, ?_⟩
  have cold' := (F).cold_mono a (show (0.15 : ℝ) ≤ 0.2 by norm_num) cold
  intro v hv
  exact ⟨l.place ⟨hu.1.trans hv.1, hv.2⟩, l.cold_later (d := true) mild20 hu.1 hv.1 hv.2 cold'.2⟩

namespace Register

local notation "U" => c.face μ Panel.upper
local notation "W" => c.face μ Panel.wide

variable (c μ) in
private def duel : Skein where
  core := (U).zone 8.5 ∩ ((U).hot 8.5 ∪ (W).hot 8.5)
  inlet := c.duo μ
  len := (W).len

local notation "heart" => Skein.core (duel c μ)

section
omit [ArcTheory] [IntegrationTheory] [GenericTheory] [AxK.Theory]
  [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

private theorem lit_belt {x : KV 4} (hx : |radius x - 3| ≤ 0.38) : belt 0.385 x := by
  intro s hs
  have gt := K.real_strictMono hs
  rw [real_decimal] at gt
  exact hx.trans (by ksolve [gt])

omit [Zoom]

private theorem level : (8.5 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩
private theorem level' : (8.8 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩

end

variable (r : Register c μ .upper)
include r

section
omit [ArcTheory] [IntegrationTheory] [GenericTheory] [AxK.Theory]

private theorem guard (hx : x ∈ heart) : belt 0.28 x.2 := by
  rcases hx.2 with h|h
  · obtain ⟨_, f⟩ := r.hot level h
    exact f.guard.belt
  · obtain ⟨_, f⟩ := r.wide.hot level h
    exact f.guard.belt

private theorem shield (hx : x ∈ heart) : Guarded c .upper x.2 :=
  ⟨r.guard hx, by simp⟩

private theorem pocket : heart ⊆ (U).pocket 8.5 :=
  fun _ h => ⟨h.1, (r.shield h).pouch⟩

omit r [Peaks] [PiecerAll] [Iron] [Press] in
private theorem dual_cold (hu : x ∈ (U).cold 8.5 0.2) (hw : x ∈ (W).cold 8.5 0.2) :
    x ∈ c.duo μ :=
  ⟨hu, zone_mono (by norm_num) hw.1, hw.2⟩

private theorem cover : (U).zone 8.5 ⊆ c.duo μ ∪ heart := by
  intro x hx
  have hx' := r.nest level hx
  by_cases u : capped ((U).score x) 0.10
  · by_cases w : capped ((W).score x) 0.10
    · have le : (0.10 : ℝ) ≤ 0.2 := by norm_num
      exact .inl (dual_cold ⟨hx, u.mono le⟩ ⟨hx', w.mono le⟩)
    · exact .inr ⟨hx, .inr ⟨hx', w⟩⟩
  · exact .inr ⟨hx, .inl ⟨hx, u⟩⟩

end

local notation "path" => scroll c Panel.wide x

private theorem meet (hx : x ∈ heart) :
    ∃ u ≥ (0 : K), Price (gain c .wide) u ∧ path u ∈ c.duo μ ∧
      ∀ v ∈ Set.Icc 0 u, path v ∈ heart := by
  have up : Walkway c μ .upper 8.5 x (trial c) :=
    ⟨r, r.trial_corridor (r.shield hx) (r.address level hx.1).safe_place.2.1,
      level, hx.1⟩
  have z := r.nest level hx.1
  have g : Guarded c .wide x.2 := ⟨r.guard hx, by simp⟩
  have wide : Walkway c μ .wide 8.5 x (trial c) :=
    ⟨r.wide, r.trial_corridor g (r.wide.address level z).safe_place.2.1,
      level, z⟩
  obtain ⟨u, hu, pu, u_hot, u_cold⟩ := up.delay
  obtain ⟨w, hw, pw, w_hot, w_cold⟩ := wide.delay
  have bd := max_le hu.2 hw.2
  refine ⟨max u w, le_max_of_le_left hu.1, ?_,
    dual_cold (u_cold _ ⟨le_max_left .., bd⟩) (w_cold _ ⟨le_max_right .., bd⟩), ?_⟩
  · rcases max_choice u w with e|e <;> rw [e] <;> assumption
  intro v hv
  rcases hv.1.eq_or_lt with rfl|pos
  · rwa [scroll_zero]
  refine ⟨up.place ⟨hv.1, hv.2.trans bd⟩, ?_⟩
  rcases le_max_iff.mp hv.2 with le|le
  · exact .inl (u_hot (pos.trans_le le) v ⟨hv.1, le⟩)
  · exact .inr (w_hot (pos.trans_le le) v ⟨hv.1, le⟩)

variable (age : c.y.slip.age = 0) (solo : c.pair = false)
include age solo

private theorem draw : (duel c μ).Fits U 8.5 (Wage.fee c.y.slip) where
  pos := r.reckoned.free
  length := (r.reckoned.duel age).pays.2
  pocket := r.pocket
  thick x hx := by
    obtain ⟨X, f⟩ := (r.address level hx.1.1).capture (d := true) hx.2
    change Low _ (retreat c .upper true x)
    rw [f.same.retreat]
    exact f.live.dawn_width age solo rfl
  stable x hx y k := by
    have g : (W).frame.pace x y :=
      (Grip.pace_iff _).mpr <| ((Grip.pace_iff _).mp k).mono r.reckoned.nest
    obtain ⟨p, t⟩ := r.lit_step age solo rfl level (r.pocket hx) k
    have s := (r.wide.lit_step age solo rfl level
      (r.nest_pocket level (r.pocket hx)) g).2
    exact ⟨p.1, Or.imp t s hx.2⟩
  chord x hx := by
    obtain ⟨u, hu, price, hit, segment⟩ := r.meet hx
    refine ⟨_, r.wide.length_price price, hit, fun v hv => ?_⟩
    rw [position]
    exact segment _ (track hu hv)

theorem daybreak : c.Daybreak μ where
  duel := ⟨_, r.draw age solo, r.reckoned.A.length_le, r.cover, fun _ h => h.2⟩
  clear hx bx by' ht hd hr :=
    ⟨r.lit_clear age solo rfl level mild20 hx.1 (lit_belt bx) (lit_belt by') rfl ht hd hr,
     r.wide.lit_clear age solo rfl level' mild20 hx.2 (lit_belt bx) (lit_belt by') rfl ht hd hr⟩

end Register
end

/-!
## A moving flag

Transport of cold zones and piercing estimates. The direction here
is the *backward* pullback of a kept region along a sway. Accordingly
the obstruction would be a fall through a cold level (opposite
crossing to the clearance argument). At such a crossing, in a slot
other than the flagged token, we have strictly positive derivative.
On the flagged token itself, current cold is ruled out outright;
for an old cold level we instead use wafer constancy.
-/

section

open ZoomCalc Room Room.Zones Room.CapStage Zinc AxK

def admitted (P : Panel) (r : Role) : Prop :=
  P = .wide → r = .bridge ∨ r = .wall

private theorem allowed {P} {r : Role} (h : Wallet.used P r.rank) :
    admitted P r := by
  intro e
  have z := h e
  cases r <;> revert z <;> decide

private theorem fades {P} {r : Role} : Coupon.fades P r.rank → owns P r := by
  unfold Coupon.fades owns
  cases P <;> cases r <;> decide

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

structure Procession (c : Coupon) (μ : K) (P : Panel) (X : Token) (w : Walk) : Prop
    extends Register c μ P where
  step : Zinc.Step c X w
  swing : w.swing
  role : admitted P X.role

variable {c : Coupon} {μ : K} {P : Panel} {X Y : Token} {w : Walk} {u : K}
variable {a t : ℝ} {d : Bool}
local notation "F" => c.face μ P
local notation "path" => w.trace
local notation "T" => Walk.length w

namespace Procession

variable (p : Procession c μ P X w)
include p

theorem start : 0 ∈ w.span := ⟨le_rfl, p.step.length.le⟩

theorem finish : T ∈ w.span := ⟨p.step.length.le, le_rfl⟩

theorem walks : Walks c X w := (p.rich.slot p.step.valid).walk p.step

theorem flag (hu : u ∈ w.span) : (Iron.get c X).flag w.day (path u) :=
  p.walks.flag p.swing hu

theorem belt (hu : u ∈ w.span) : belt 0.01 (path u).2 :=
  p.belt_located (p.rich.located p.step.valid _ false _ (.inr (p.flag hu)))

theorem lifts {f : Pin → K} (hf : Lifts f) :
    LiftsOn (fun u => f (path u)) w.span :=
  hf.comp (.pair (.const _) p.walks.regular) (Set.mapsTo_univ ..)

theorem der [ArcTheory] {f : Pin → K} (hu : u ∈ w.span) (hf : HolAt f (path u)) :
    HasDifZ (fun u => f (path u)) u 1 (difZ f (path u) (0, w.velocity u)) :=
  ((HasDifZ.const _).pair ((p.walks.hol hu).hasDifZ _)).comp hf

local notation "Q" => query P (path u)

theorem due (hu : u ∈ w.span) (anc : Anchor c Q) : Due c Q X :=
  due_flag anc p.step.valid (p.flag hu)

theorem current (hu : u ∈ w.span) (anc : Anchor c Q) : On c X w Q u :=
  ⟨anc, (p.due hu anc).rank, rfl, .inl p.swing,
    fun e => ⟨p.swing, p.role (beq_iff_eq.mp e)⟩, rfl, hu⟩

theorem tangent (hu : u ∈ w.span) (anc : Anchor c Q) :
    w.velocity u ∈ (panelReply c P (path u) X).test := by
  obtain ⟨_, _, e, h⟩ := p.walks.tangent (p.current hu anc)
  rw [e rfl, one_smul] at h
  exact h

theorem strike (hu : u ∈ w.span) (f : Capture c μ P d (path u) Y)
    (ne : X ≠ Y) {α} (hα : α ∈ heights) :
    let z := (panelReply c P (path u) Y).slope d α (path u) (w.velocity u)
    0 < z ∧ Low 0 z := by
  have side : X.role = .pole → Y.role ≠ .wall := by
    intro xp yw
    have own := yw ▸ f.own
    have wide : P = .wide := by
      cases P
      · rfl
      · cases own <;> contradiction
      · cases own
    rcases p.role wide with e|e <;> rw [xp] at e <;> cases e
  have cross := f.cross (p.due hu f.anchored) f.due ne
  have tangent := p.tangent hu f.anchored
  exact ⟨cross.strict d side tangent hα, cross.high d rfl side tangent hα⟩

theorem at_zone (ha : a ∈ levels) (end_ : path T ∈ zone c.y P a)
    (hu : u ∈ w.span) : path u ∈ zone c.y P a :=
  p.gold.movement_zone p.step (levels_fee ha) (fun e => ⟨p.swing, p.role e⟩)
    u hu T ⟨hu.2, le_rfl⟩ end_

variable [ArcTheory] [IntegrationTheory] [GenericTheory]

local notation "V" => value c Y d false

private theorem keep_other (ht : t ∈ mild) (at' : ∀ u ∈ w.span, Address c μ P (path u))
    (y : Y.Valid) (own : owns P Y.role) (ne : X ≠ Y)
    (h : capped (V (path T)) (t-50)) : capped (V (path 0)) (t-50) := by
  by_contra bad
  obtain ⟨s, hs, e, last⟩ := fall_cross p.step.length.le
    (p.lifts ((p.rich.slot y).value_lifts _ _)) bad h
  have z := lapse_temp ht e
  have span : s ∈ w.span := ⟨hs.1, hs.2.le⟩
  have f := (at' s span).high_owner (d := d) y own (by ksolve [z.1])
  obtain ⟨hol, α, hα, r, hr, eq⟩ := f.rate f.due (.inl rfl) (d := d)
    ⟨by ksolve [z.1], by ksolve [z.2]⟩ (w.velocity s)
  have der := p.der span hol
  rw [eq] at der
  obtain ⟨v, hv, up⟩ := poke_right der (div_pos (p.strike span f ne hα).1 hr) hs.2
  exact up.not_ge (last v hv).le

theorem keep (later : d = true ∨ P.top) (ha : a ∈ levels) (ht : t ∈ mild)
    (z : path T ∈ zone c.y P a) (hc : capped (score c P d (path T)) t) :
    capped (score c P d (path 0)) t := by
  have at' u (hu : u ∈ w.span) := p.address ha (p.at_zone ha z hu)
  apply ((at' 0 p.start).cold ht).mp
  intro Y y own
  have last := at' T p.finish
  have end_ := (last.cold ht).mpr hc Y y own
  by_cases ne : X = Y
  · subst Y
    cases d
    · have hp := top_iff.mp (later.resolve_left (by decide))
      obtain ⟨s, h⟩ := p.walks.wafer
      have wafer u (hu : u ∈ w.span) : High 0 (value c X false false (path u) - s) :=
        h (p.current hu ((at' u hu).anchor (fun e => (hp e).elim)))
      apply end_.high
      simpa only [sub_sub_sub_cancel_right] using (wafer 0 p.start).sub (wafer T p.finish)
    · exact (last.expires y own ht hc (p.flag p.finish)).elim
  exact p.keep_other ht at' y own ne end_

end Procession

namespace Register

variable (r : Register c μ P) {j : Year.Rank} {v : K}
include r

private theorem line (use : Wallet.used P j) {x y}
    (h : Wallet.sways (c.day d) v j x y) :
    x = y ∨ ∃ X w, Procession c μ P X w ∧
      w.trace 0 = (v, x) ∧ w.trace w.length = (v, y) := by
  rcases r.sways h with e | ⟨X, w, rfl, step, swing, _, rfl, rfl, rfl⟩
  · exact .inl e
  exact .inr ⟨X, w, ⟨r, step, swing, allowed use⟩, rfl, rfl⟩

theorem expires (fade : Coupon.fades P j) (ha : a ∈ levels) (ht : t ∈ mild) :
    Wallet.expires (c.day d) v j {x | (v, x) ∈ (F).cold a t} := by
  intro x hx alive
  obtain ⟨X, rfl, hX, flag⟩ := r.alive alive
  exact (r.address ha hx.1).expires hX (fades fade) ht hx.2 flag

theorem pocket_secure (use : Wallet.used P j) (ha : a ∈ levels) :
    Wallet.secure (c.day d) v j {x | (v, x) ∈ (F).pocket a} := by
  intro x y h hy
  rcases r.line use h with rfl | ⟨X, w, p, ex, ey⟩
  · exact hy
  have zone := ((r.sealed.patrol v).zone ha P j use).secure d h hy.1
  have bx := p.belt p.start
  rw [ex] at bx
  refine ⟨zone, belt_mono bx (by norm_num), ?_⟩
  rintro rfl
  have B := r.booth ha hy
  have loc : y ∈ Wallet.zone c.y v .lower 10 :=
    zone_mono ha.2 (P := .lower) (b := c.y) (a₂ := 10) (a₁ := a) (a := (v, y)) hy.1
  have lee := ((r.sealed.shore v).split topLevel).le (.inr loc)
  exact ((r.harbor v).secure d j h ⟨B.paid, B.hood rfl⟩ (.inr lee)).2

variable [ArcTheory] [GenericTheory] [IntegrationTheory]

private theorem secure {k} (later : k = true ∨ P.top) (use : Wallet.used P j)
    (ha : a ∈ levels) (ht : t ∈ mild) :
    Wallet.secure (c.day d) v j
      {x | (v, x) ∈ zone c.y P a ∧ capped (score c P k (v, x)) t} := by
  intro x y h hy
  rcases r.line use h with rfl | ⟨X, w, p, ex, ey⟩
  · exact hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← ex]
  rw [← ey] at hy
  exact ⟨p.at_zone ha hy.1 p.start, p.keep later ha ht hy.1 hy.2⟩

variable [AxK.Theory]

theorem shines : c.Shines μ P where
  ok := r.ok
  pays := (r.fits P).pays
  length_le := (r.fits P).length_le
  target _ := r.target
  horizontal _ := r.horizontal
  secure _ _ _ use _ ha _ ht :=
    r.secure (.inl rfl) use ha (mild_threshold ht)
  expires _ _ _ fade _ ha _ ht := r.expires fade ha (mild_threshold ht)
  pocket _ _ _ use _ := r.pocket_secure use
  into_pair := r.into_pair
  out_of_pair := r.out_of_pair

end Register

section
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [AxK.Theory]

theorem Register.low (r : Register c μ .lower) : c.LowReady μ where
  lo := r.shines
  above hx :=
    let ⟨_, f⟩ := r.hot topLevel hx
    f.usable.high r.toShelf
  polar _ hx := (r.booth topLevel hx).hood rfl
  expires d v j hj := by
    intro x hx
    have b := r.booth topLevel hx
    exact (r.harbor v).expires d j (hj.trans_lt (by decide)) ⟨b.paid, b.hood rfl⟩

theorem Register.high (r : Register c μ .upper) : c.HighReady μ :=
  have mild8 : (0.8 : ℝ) ∈ mild := ⟨by norm_num, by norm_num⟩
  { wide := r.wide.shines
    hi := r.shines
    nest := fun _ => r.nest_probes
    below := r.below
    daybreak := r.daybreak
    passes := fun pair => r.wide.passes pair topLevel mild8
    stale := fun _ _ _ use =>
      r.wide.secure (k := false) (d := true) (.inr rfl) use topLevel mild8 }

end

namespace Procession

theorem returns (p : Procession c μ .wide X w) (pair : c.pair)
    (h : ∀ u ∈ w.span, Booth c μ .wide (path u))
    (hx : w.run T ∈ Panel.crown c.y.hall) :
    w.run 0 ∈ Panel.crown c.y.hall := by
  have b := h T p.finish
  have g := p.due p.finish b.anchored
  have role := (b.voice g).seen.crown hx
  have claim : Seal.roost.earned c μ := ⟨p.license, pair⟩
  apply (p.polish p.step.valid (b.quote g).rank).downwind claim role w p.step p.swing _ hx
  intro u hu
  have bu := h u hu
  refine ⟨bu.std.charge, p.due hu bu.anchored, p.flag hu, ?_⟩
  have clear := bu.clear
  rw [sideClear, ite_eq_right (by decide), peak, bu.shell.lat] at clear
  exact sub_le_comm.mp clear.le

variable [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory]

local notation "D" => depth c P true ∘ path

theorem pierces (p : Procession c μ P X w) (off : ¬owns P X.role)
    (at' : ∀ u ∈ w.span, Address c μ P (path u))
    {r} (hr : coarse c ≤ r) (thin : High r ((D) 0)) :
    Low 0 (difZ (D) 0 1) ∧ (High r ((D) T) → High r T) := by
  let d u := difZ (D) u 1
  let l := -gamma c.y.hall
  have lift : LiftsOn (D) w.span := p.lifts (p.lifts_depth true)
  have rate u (hu : u ∈ w.span) (hl : l ≤ (D) u) :
      0 < d u ∧ Low 0 (d u) ∧ HasDifZ (D) u 1 (d u) := by
    obtain ⟨Y, f⟩ := (at' u hu).from_depth hl
    have ne : X ≠ Y := by rintro rfl; exact off f.own
    have df := p.der hu f.hol
    rw [f.dif] at df
    have z := p.strike hu f ne (α := 0) ⟨by norm_num, by norm_num⟩
    have e : d u = _ := df.difZ
    rw [e]
    exact ⟨z.1, z.2, df⟩
  have init : l < (D) 0 := by
    have small := (thin.mono hr).abs_lt p.gamma_stamp.low
    rw [abs_of_pos p.gamma_stamp.pos] at small
    exact (abs_lt.mp small).1
  have clear u (hu : u ∈ w.span) : l ≤ (D) u := by
    have sub : Set.Icc 0 u ⊆ w.span := Set.Icc_subset_Icc le_rfl hu.2
    have h : (D) 0 + 0 * (u-0) ≤ (D) u := by
      apply barrierLower hu.1 (lift.mono sub) init (by simpa)
      intro t ht hl
      have z := rate t (sub ⟨ht.1.le, ht.2.le⟩) hl
      exact ⟨_, z.1.le, z.2.2⟩
    exact init.le.trans (by simpa using h)
  have good u (hu : u ∈ Set.Ioo 0 T) :=
    let hu' : u ∈ w.span := ⟨hu.1.le, hu.2.le⟩
    (rate u hu' (clear u hu')).2
  refine ⟨(rate 0 p.start init.le).2.1, fun end_ => ?_⟩
  obtain ⟨u, hu, e⟩ := mean_valueZ p.step.length lift (fun u hu => (good u hu).2)
  have low := (good u hu).1
  have high := (end_.sub thin).div low
  rw [e, sub_zero, sub_zero, mul_div_cancel_left₀ _ low.ne_zero] at high
  exact high

end Procession

/-! Issuing heels in every lane: stability under nudges, compatibility
of the motion tested by a token and that tested by the lane. -/

variable {i : Seal} {x y : Pin}

section
omit [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Peaks]
  [PiecerAll] [Iron] [Loom] [Facia] [Press]

private theorem roles (b : Badge i P) {r} (h : wants i r) :
    admitted P r ∧ (hard i r ↔ ¬owns P r) ∧ subWidth P r = false := by
  unfold admitted owns hard
  cases b <;> cases r <;> revert h <;> decide

end

open Quote (Relative)

namespace Post

variable (p : Post c μ P x i) (g : wants i X.role) (hx : X.Valid)
    (fl : (Iron.get c X).flag d x)
include p g hx fl

theorem chosen : i.chooses X.role := by
  by_cases hr : i = .roost
  · subst i
    have e := (p.gleam (due_flag p.anchored hx fl)).crown (p.roost rfl)
    rw [e]
    rfl
  simpa [wants, hr] using g

variable [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory]

theorem into (k : (i.grid c μ).near x y) (l : Linked c P true x y) :
    y ∈ i.goal c μ X d x := by
  have rel := ((p.payment k l).paid_slot
    (due_flag p.anchored hx fl)).relative (roles p.badge g).2.2 d
  rw [Seal.goal, p.badge.query_eq]
  exact ⟨k, fun _ => rel⟩

theorem from_box (soft : ¬hard i X.role) (h : y ∈ i.goal c μ X d x) :
    (i.grid c μ).near x y ∧ Linked c P true x y := by
  rw [Seal.goal, p.badge.query_eq] at h
  refine ⟨h.1, (p.linked h.1).mpr ?_⟩
  intro Y f
  have due := due_flag p.anchored hx fl
  have own := not_not.mp (mt (roles p.badge g).2.1.mpr soft)
  obtain rfl := p.unique due f.due own f.own
  have rel := h.2 p.badge.exposed
  cases d
  · exact (p.quote due).forward (p.nudge h.1) fl
      ((p.gleam due).ride _ _ h.1).2.1 rel
  · exact rel

end Post

structure Permit (c : Coupon) (μ : K) (i : Seal) (P : Panel) (a : ℝ) : Prop
    extends Register c μ P where
  badge : Badge i P
  claim : i.earned c μ
  level : a ∈ levels

local notation "L" => lane i c μ P a

omit [Peaks] [PiecerAll] [Iron] [Press] in
private theorem pocket :
    x ∈ (L).pocket ↔ x ∈ (F).pocket a ∧ (i = .roost → x ∈ (F).roost) := by
  by_cases h : i = .roost <;> simp [lane, h]

namespace Permit

variable (q : Permit c μ i P a)
include q

theorem issue (hx : x ∈ (L).pocket) : Post c μ P x i :=
  let h := pocket.mp hx
  ⟨q.booth q.level h.1, q.badge, q.claim, fun e => (h.2 e).2.2⟩

private theorem thin (h : (L).thin x) : High (L).T (depth c P true x) := by
  apply h.2.of_abs_le
  apply le_trans _ (le_abs_self _)
  exact le_add_of_nonneg_right (q.retreat_pos P true x).le

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [AxK.Theory]

omit [IntegrationTheory] in
theorem ok : (L).OK where
  near := grid_equivalence ..
  keeps hx e := by
    have pay := (q.issue hx).payment e.1 e.2
    have h := pocket.mp hx
    exact ⟨pocket.mpr ⟨pay.pocket q.level h.1, fun r => pay.roost (h.2 r)⟩,
      (q.issue hx).exposures (d := true) e.1⟩
  pos _ _ := q.retreat_pos P true _
  slow hx ex k := ((q.issue hx).patch ex).slow _ k
  arc hx ex := ((q.issue hx).patch ex).depth
  high hx ex k := ((q.issue hx).patch ex).high _ k

theorem contact (hx : X.Valid) (g : wants i X.role) : Contact i c μ (L) X where
  choose _ _ fl h := (q.issue h).chosen g hx fl
  into _ _ fl h := fun _ k => (q.issue h).into g hx fl k.1 k.2
  from_box _ _ soft fl h := fun _ => (q.issue h).from_box g hx fl soft
  back w hr step swing all end_ := by
    have p : Procession c μ P X w := ⟨q.toRegister, step, swing, (roles q.badge g).1⟩
    subst i
    obtain rfl := (pocket.mp end_).2 rfl |>.1
    have h := (pocket.mp end_).2 rfl
    exact ⟨rfl, h.2.1, p.returns h.2.1
      (fun u hu => q.booth topLevel (all u hu).2) h.2.2⟩
  pierces w hard step swing all start := by
    have r := roles q.badge g
    have p : Procession c μ P X w := ⟨q.toRegister, step, swing, r.1⟩
    have h := p.pierces (r.2.1.mp hard)
      (fun u hu => (q.issue (all u hu).2).toAddress)
      (q.coarse_grid q.badge) (q.thin start)
    exact ⟨h.1, fun s => h.2 (q.thin s)⟩

theorem rangePermit : RangePermit i c μ P a where
  ok := q.ok
  fine _ h := fun _ => (q.issue h).fine
  charge _ h := (q.issue h).charge
  roost _ h := q.crown_bounds h.2.2.2
  contact _ := q.contact

end Permit

theorem Market.floor (m : Market c μ) (lower : c.Lower)
    (hx : x.2 ∈ (floorSet c).region) : Seal.floor.charge c x := by
  have atlas : c.y.atlas x.1 = c.y.atlas 0 := by
    have e : c.y.ledger x.1 = c.y.ledger 0 := lower.fixed false x.1
    rw [Silo.Brochure.atlas, Silo.Brochure.atlas, e]
  have h : x.2 ∈ c.y.twin x.1 10 := by
    rw [Silo.Brochure.twin, atlas]
    exact capped.mono hx.2.2 (by norm_num)
  have lee := (m.sealed.shore x.1).twin h
  have polar := m.polar (belt_shell hx.1)
    (hood_mono hx.2.1 (by norm_num) (by norm_num))
  refine ⟨hx.1, m.gold.anchor ?_ ?_, hx.2.1⟩
  · refine ⟨?_, .inl lee.1, fun _ => .inr ⟨show (8 : ℤ) ≤ 8 from le_rfl, polar⟩, ?_⟩
    · change (8 : ℤ) ∈ Set.Icc 3 9
      exact ⟨by decide, by decide⟩
    · intro e; cases e
  · change capped (cost c 8 false false x) _
    rw [← m.gold.through]
    exact lee.2.mono (by norm_num)

/-! Comparison to the Pier on its slab at birth: the meter of
coldness reads only pole slots, so is controlled by owner tests.
-/

variable [Pole.Survey] [Keel] [Wallet.Slipway] {p₀ : Province}

theorem Register.holds (r : Register c μ P)
    (birth : Wallet.Birth p₀ c.y) (solo : c.pair = false) (pole : owns P .pole) :
    c.Holds μ P := by
  intro x hx
  have marks := ((r.address (a := 8.5) ⟨by norm_num, by norm_num⟩ hx.1).cold
    (d := true) mild20).mpr hx.2
  have fixed : c.y.ledger x.1 = c.y.ledger 0 :=
    congrArg₂ Ledger.mk (birth.nom _) ((birth.graze _).trans (birth.graze 0).symm)
  have h : Wallet.mark c.y .pole x.2 ≤ K.real 0.34 - 50 := by
    rw [Wallet.mark_le_iff]
    refine ⟨by rw [real_decimal]; ksolve [], ?_⟩
    intro i hi
    have le := marks ⟨.pole, i⟩ hi pole (0.34 - 50) (by norm_num)
    rw [value, sleeve, show c.day true = c.y from r.solo solo, fixed, map_sub, map_ofNat] at le
    exact le
  rw [Wallet.Slipway.eq]
  intro hy
  refine ⟨hy, ?_⟩
  rintro ⟨e, he, high⟩
  have low := K.real_strictMono he
  rw [map_zero] at low
  change _ ≤ Wallet.mark c.y .pole x.2 + 50 - _ at high
  exact low.not_ge (by ksolve [high, h])

end

/-!
## Reading off the vane

Pass between its polar-coordinate tests and the two upper sweeps.
Above the peak, only bridge tokens can be close, so the
one-slot bounds on the vane are enough.
-/

open ZoomCalc Room Room.Zones Room.CapStage Zinc AxK

open RSky

section
variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Peaks]
variable {c : Coupon} {μ : K}

omit [Block] [Grain] [Peaks]

private theorem point_eq (z) :
    c.point z = ktx (z 0) ((3 + c.y.hall.s * z 2) • unit (z 1) (z 3)) := rfl

private theorem radius_eq [AxK.Theory] {z : KV 4}
    (h : 0 ≤ 3 + c.y.hall.s * z 2) :
    radius (c.point z) = 3 + c.y.hall.s * z 2 := by
  change srad (c.point z) = _
  rw [point_eq, srad, ksp_ktx, smul_dotProduct, dotProduct_smul, dot_unit,
    smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq h]

private theorem ray_eq [AxK.Theory] {z : KV 4}
    (h : 0 < 3 + c.y.hall.s * z 2) :
    ray (c.point z) = ktx 0 (unit (z 1) (z 3)) := by
  rw [ray, radius_eq h.le]
  change _ • ktx 0 (ksp (c.point z)) = _
  rw [point_eq, ksp_ktx]
  funext i
  cases i using Fin.cases with
  | zero => exact mul_zero _
  | succ j => exact inv_mul_cancel_left₀ h.ne' _

private theorem arc_point [ElemTheory] {z : K → KV 4}
    (h : Arc z)
    (h₁ : ∀ t ∈ delta, Price 0 (z t 1 - z 0 1))
    (h₃ : ∀ t ∈ delta, Price 0 (z t 3 - z 0 3)) :
    Arc (fun t => c.point (z t)) := by
  simp only [point_eq]
  apply (h.apply 0).ktx
  apply Arc.smul (.add (.const _) (.mul (.const _) (h.apply 2)))
  have hc := (h.apply 3).cos h₃
  rw [arc_pi_iff]
  intro i
  fin_cases i
  · exact hc.mul ((h.apply 1).cos h₁)
  · exact hc.mul ((h.apply 1).sin h₁)
  · exact (h.apply 3).sin h₃

omit [Request] [Design] [Forecast]
variable {r : ℝ}

private theorem product {x y z t : K} (p : Price 0 x) (q : Price 0 t)
    (h : High r (x-y)) (g : High r (z-t)) : High r (x*z-y*t) := by
  rw [← sub_add_sub_cancel (x*z) (x*t) (y*t), ← mul_sub, ← sub_mul]
  exact (show High r _ from zero_add r ▸ p.mul_high g).add (add_zero r ▸ h.mul_price q)

private theorem cos_high {x y : K} (h : High r (x-y)) : High r (x.cos - y.cos) :=
  h.of_abs_le (K.abs_cos_sub_cos_le ..)

private theorem sin_high {x y : K} (h : High r (x-y)) : High r (x.sin - y.sin) :=
  h.of_abs_le (K.abs_sin_sub_sin_le ..)

private theorem unit_high {x y z t : K}
    (h : High r (x-y)) (g : High r (z-t)) :
    High r (ktx 0 (unit x z) - ktx 0 (unit y t)) := by
  rw [high_pi_iff]
  intro i
  fin_cases i
  · change High _ ((0 : K)-0)
    rw [sub_self]
    exact .zero
  · exact product (.cos _) (.cos _) (cos_high g) (cos_high h)
  · exact product (.cos _) (.sin _) (cos_high g) (sin_high h)
  · exact sin_high g

end
variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

variable {c : Coupon} {μ τ : K} {b : Vane} {v : K} {z : KV 4}
variable {X : Token} {d : Bool}

local notation "H" => c.y.hall
local notation "U" => c.face μ Panel.upper
local notation "W" => c.face μ Panel.wide
local notation "x" => ((v, c.point z) : Pin)

private theorem Market.through (m : Market c μ) :
    ((c.day d).atlas v).through 9 (c.point z) = cost c 9 d false x :=
  m.gold.through 9 d x

private theorem Market.close (m : Market c μ) (hx : X.Valid)
    {r} (hr : r < (20 : K)) (high : r < sensed c X d v z) :
    r < ((c.day d).atlas v).through 9 (c.point z) := by
  rw [m.through]
  by_contra! h
  rcases through_le_iff.mp h with h|h
  · exact hr.not_ge h
  · exact high.not_ge (h.2 X hx X.rank_mem.2)

structure Flight (c : Coupon) (μ τ : K) (b : Vane) : Prop extends Register c μ .upper where
  peak_bound (z : KV 4) : peak z ≤ 0.24
  points : c.Points μ τ b
  bias (v t φ : K) : 0 ≤ (c.z.ledger v).graze.a t φ
  beam : Beam c b
  pair : c.pair

namespace Flight

variable (f : Flight c μ τ b)
include f

variable (top : b.Top z)
include top

private theorem z_low : 0.24 - (H).d ≤ z 2 := by
  have hi := top.1
  rw [f.points.d] at hi
  ksolve [hi, f.power (q := 273) (by decide)]

private theorem z_pos : 0.239 ≤ z 2 := by
  ksolve [f.z_low top, f.small]

private theorem r_pos : 0 < 3 + (H).s * z 2 := by
  have pos := mul_pos f.spin_pos (show 0 < z 2 by ksolve [f.z_pos top])
  ksolve [pos]

variable [AxK.Theory]

private theorem rad : (H).R (c.point z) = z 2 := by
  change (radius _ - _) / _ = _
  rw [radius_eq (f.r_pos top).le, add_sub_cancel_left,
    mul_div_cancel_left₀ _ f.spin_pos.ne']

private theorem high : 0.239 ≤ (H).R (c.point z) := by
  rw [f.rad top]; exact f.z_pos top

private theorem above_point :
    Zinc.far H (c.point z) ∧ side H .upper (c.point z) := by
  refine ⟨f.far (by ksolve [f.high top]), ?_⟩
  rw [side, ite_eq_right (by decide), f.rad top]
  ksolve [f.z_low top, f.grain, f.dial.1, f.cut_le (c.point z), f.peak_bound (c.point z)]

private theorem pouch : x ∈ (U).pouch := by
  refine ⟨.of_le ?_, by simp⟩
  have pos : 0 ≤ z 2 := by ksolve [f.z_pos top]
  rw [radius_eq (f.r_pos top).le, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg f.spin_pos.le pos), real_decimal]
  exact (mul_le_mul f.spin_small top.2.1 pos (by ksolve [])).trans (by ksolve [])

private theorem only_bridge (hx : X.Valid) (ne : X.role ≠ .bridge) :
    sensed c X d v z < -60 :=
  lt_of_not_ge fun hi =>
    ((f.rich.located hx d false x (.inl hi)).bridge ne).not_ge (f.high top)

omit top

private theorem budget (need : b.Needed 53.6 v z) (hx : X.Valid) :
    capped (sensed c X false v z) 4 := by
  apply capped.of_le
  rw [map_ofNat]
  by_cases e : X.role = .bridge
  · exact f.beam.needed ⟨hx, e⟩ need
  · exact (f.only_bridge need.1 hx e).le.trans (by ksolve [])

private theorem place (need : b.Needed 53.6 v z) :
    x ∈ (U).pocket 4 :=
  let a := f.above_point need.1
  ⟨(f.read_zone (a := 4) ⟨by norm_num, by norm_num⟩ false).mpr
    ⟨a.1, a.2, fun _ => f.budget need⟩, f.pouch need.1⟩

section
omit f [AxK.Theory] [Request] [Design] [Forecast] [Block] [Zoom]
  [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

private theorem four : (4 : ℝ) ∈ levels := ⟨by norm_num, by norm_num⟩
private theorem temp : (0.2 : ℝ) ∈ mild := ⟨by norm_num, by norm_num⟩
private theorem fee96 : (0.96 : ℝ) ∈ fees := ⟨by norm_num, by norm_num⟩
end

private theorem pocket (need : b.Needed 53.6 v z) : x ∈ (W).pocket 4 :=
  f.nest_pocket four (f.place need)

private theorem cold_upper (need : b.Needed 53.6 v z) : x ∈ (U).cold 4 0.2 := by
  have h := (f.place need).1
  refine ⟨h, ((f.address four h).cold (d := true) temp).mp ?_⟩
  intro X hx own
  have ne : X.role ≠ .bridge := by
    rcases own with e|e <;> rw [e] <;> decide
  exact cold60 temp (f.only_bridge need.1 hx ne).le

omit [AxK.Theory] in
private theorem need_mono {r} (need : b.Needed r v z) (hr : r ≤ 53.6) :
    b.Needed 53.6 v z := by
  have pos : 0 < b.now.width.wide := by
    rw [f.points.now]
    exact (f.day false).stamps.wide.pos
  exact ⟨need.1, fun h => (need.2 h).trans (mul_le_mul_of_nonneg_right hr pos.le)⟩

private theorem cold_wide (need : b.Needed 53.6 v z)
    (hit : ∀ X, bridge X → sensed c X d v z ≤ -49.8) :
    x ∈ (W).zone 4 ∧ capped (score c .wide d x) 0.2 := by
  have h := (f.pocket need).1
  refine ⟨h, ((f.wide.address four h).cold temp).mp ?_⟩
  intro X hx _
  by_cases e : X.role = .bridge
  · apply capped.of_le
    rw [map_sub, real_decimal, map_ofNat]
    exact (hit X ⟨hx, e⟩).trans (by ksolve [])
  exact cold60 temp (f.only_bridge need.1 hx e).le

private theorem early (need : b.Needed 0.01 v z) :
    x ∈ ((c.single false).face μ .wide).cold 4 0.2 :=
  f.cold_wide (d := false) (f.need_mono need (by ksolve []))
    (fun _ h => f.beam.early h need)

private theorem early_safe (need : b.Needed 0 v z) : x ∈ (W).cold 4 0.2 :=
  f.cold_wide (d := true) (f.need_mono need (by ksolve []))
    (fun _ h => f.beam.safe h need)

omit [AxK.Theory] in
private theorem cost_awash (h : b.Awash v z) :
    1.1 < (c.y.atlas v).through 9 (c.point z) ∧
      19 < (c.z.atlas v).through 9 (c.point z) := by
  obtain ⟨X, hX, now, next⟩ := f.beam.awash h
  exact ⟨f.close hX.1 (by ksolve []) now, f.close hX.1 (by ksolve []) next⟩

omit [AxK.Theory] in
private theorem splashes (h : b.Awash v z) : x ∉ zone c.y .upper 0.96 := by
  intro hz
  have cap := ((f.gold.zone false _ _ fee96).mp hz).2.2
  have bound : cost c 9 false false x ≤ K.real 1.1 :=
    cap _ (by norm_num)
  rw [← f.through, real_decimal] at bound
  exact (f.cost_awash h).1.not_ge bound

theorem route (h : b.Awash v z) {o : Coupon} (m : Market o μ)
    (hall : o.y.hall = H)
    (move : Wallet.zone o.y v .upper 0.96 ⊆ Wallet.zone c.y v .upper 0.96)
    (below : ¬b.Top z → ∃ X, bridge X ∧ 1.1 < sensed o X false v z) :
    0.96 < (o.y.atlas v).through 9 (c.point z) := by
  have same : o.point z = c.point z := by rw [Coupon.point, Coupon.point, hall]
  by_cases top : b.Top z
  · by_contra! bad
    apply f.splashes h
    have a := f.above_point top
    apply move
    apply (m.gold.zone false .upper x fee96).mpr
    rw [hall]
    refine ⟨a.1, a.2, capped.of_le ?_⟩
    rw [real_decimal]
    rw [← same] at bad ⊢
    exact (m.through (d := false)).symm.le.trans bad
  obtain ⟨X, hX, hi⟩ := below top
  rw [← same]
  exact lt_trans (by ksolve []) (m.close hX.1 (by ksolve []) hi)

omit [AxK.Theory] in
private theorem collar_cap {y : K} (hy : |y| ≤ 2*b.d ^ s 271) :
    capped (|y| / (H).d ^ s 270) 1 := by
  apply capped.of_le
  have pos := pow_pos f.dial.1 (s 270)
  rw [map_one, div_le_one pos]
  have le : s 270 < s 271 :=
    (Slot.lt_step _).trans_le (s_step (by decide) (by decide) (by decide))
  have p := pow_le_pow_of_le_one f.dial.1.le (f.dial.2.trans (by norm_num))
    (show s 270 + 1 ≤ s 271 from le)
  rw [pow_succ] at p
  rw [f.points.d] at hy
  ksolve [hy, p, mul_le_mul_of_nonneg_left f.dial.2 pos.le]

private theorem roost (t : b.Top z) (h : b.Collar z) : x ∈ (W).roost := by
  refine ⟨rfl, f.pair, f.collar_cap ?_, f.collar_cap ?_⟩
  · rw [ray_eq (f.r_pos t)]
    have small := K.abs_sin_sub_sin_le (z 3) 0
    rw [K.sin_zero, sub_zero, sub_zero] at small
    exact small.trans h.2
  · rw [f.rad t]; exact h.1

section
omit [AxK.Theory]

private theorem angular : b.angularFee = Wage.palm c.dw c.y.slip := by
  rw [Vane.angularFee, Vane.hubFee, f.points.dw, f.points.now]

private theorem palm_pos : 0 < b.angularFee := by
  rw [f.angular]
  exact f.reckoned.palm_pos

private theorem high_fee : max (rate c .wide) (Wage.palm c.dw c.y.slip) ≤ b.fee := by
  have le : s 272.5 < s 272.6 :=
    (Slot.lt_step _).trans_le (s_step (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [Vane.fee, f.angular, Vane.spatialFee, f.points.dw]
  exact max_le_max
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Nat.cast_le.mpr le.le)) f.nonneg) le_rfl
end

variable {v' : K} {z' : KV 4}
local notation "y" => ((v', c.point z') : Pin)

private theorem breeze (t : b.Top z) (t' : b.Top z')
    (wind : b.Wind v v' z z') : (W).breeze.wind (W).frame x y := by
  have mv := wind.1
  rw [f.angular, Vane.Moves, f.points.mu] at mv
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mv
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · rw [ray_eq (f.r_pos t'), ray_eq (f.r_pos t)]
    exact unit_high h₃ (h₅.mono ((le_max_right _ _).trans f.high_fee))
  · rw [ray_eq (f.r_pos t'), ray_eq (f.r_pos t)]
    exact sin_high (h₅.mono f.high_fee)
  · change High _ (stride (H).s _ _)
    rw [Tiny.stride_eq (u := c), f.rad t', f.rad t]
    exact h₄.mono f.high_fee

omit [AxK.Theory] in
private theorem weight_pos :
    0 < b.next.width.wide + b.a v z * b.surcharge := by
  have ha : 0 ≤ b.a v z := by
    simp only [Vane.a, f.points.hub]
    exact f.bias ..
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg ha f.points.quality.surcharge_pos.le)
  rw [f.points.next]
  exact (f.day true).stamps.wide.pos

omit f [AxK.Theory] [Request] [Design] [Forecast] [Block] [Grain] [Peaks]
    [PiecerAll] [Iron] [Loom] [Facia] [Press] in
private theorem charge_rat {a r m e : K} (hp : 0 < m) (hle : m ≤ 100*e)
    (h : High 0 (a / (|r| + m))) : High 0 (a / (|r| + e)) := by
  have pe : 0 < |r| + e := by ksolve [hp, hle, abs_nonneg r]
  have pm : 0 < |r| + m := add_pos_of_nonneg_of_pos (abs_nonneg _) hp
  have w : Price 0 ((|r|+m)/(|r|+e)) :=
    (Price.ofNat 100).of_le (div_nonneg pm.le pe.le)
      ((div_le_iff₀ pe).mpr (by change _ ≤ 100*_; ksolve [hle, abs_nonneg r]))
  have s := h.mul_price w
  rwa [div_mul_div_cancel₀ pm.ne', zero_add] at s

variable [ArcTheory] [GenericAPI.SizeTheory]

private theorem palm (need : b.Needed 53.6 v z) (t' : b.Top z')
    (h : b.Collar z) (h' : b.Collar z') (a : b.a v z ≤ 56 * b.now.width.wide)
    (wind : b.Wind v v' z z') : (W).palm x y := by
  have k := f.breeze need.1 t' wind
  have p := (f.wide.booth four (f.pocket need)).upgrade (f.roost need.1 h)
  refine ⟨k, (p.linked («y» := y) (d := true) k).mpr ?_⟩
  intro X g
  have role := (p.gleam g.due).crown (p.roost rfl)
  obtain ⟨eq, bound⟩ := f.beam.collar ⟨g.valid, role⟩ need h p.charge g.due
  unfold Quote.Relative
  change High 0 (((reply c X (Seal.roost.query x)).D true y -
    (reply c X (Seal.roost.query x)).D true x) /
    (|(reply c X (Seal.roost.query x)).D true x| + _))
  rw [eq v z h, eq v' z' h']
  apply charge_rat f.weight_pos (bound a).2
  rw [← add_assoc]
  exact wind.2

theorem leads [ElemTheory] : c.Leads μ b where
  awash h :=
    let w := f.cost_awash h
    ⟨lt_trans (by ksolve []) w.1, w.2⟩
  needed h := ⟨f.place h, f.cold_upper h⟩
  early := f.early
  safe := f.early_safe
  probes a ha := by
    obtain ⟨arc, probes⟩ := ha
    have move t (ht : t ∈ delta) := (probes t ht).2.2.2.1
    have arc' : Arc (fun t => c.point (a t).2) := by
      have ang := f.palm_pos.le
      have fee := ang.trans (show b.angularFee ≤ b.fee from le_max_right ..)
      exact arc_point arc.snd (fun t ht => (move t ht).2.2.1.price.mono ang)
        (fun t ht => (move t ht).2.2.2.2.price.mono fee)
    obtain ⟨need, h, bnd, -⟩ := probes 0 zero_mem_delta
    have roost t (ht : t ∈ delta) :=
      f.roost (v := (a t).1) (probes t ht).1.1 (probes t ht).2.1
    refine ⟨.inr ⟨arc.fst.pair arc', ⟨f.pocket need, roost 0 zero_mem_delta⟩, ?_⟩, roost⟩
    intro t ht
    obtain ⟨need', h', -, wind⟩ := probes t ht
    exact f.palm need need'.1 h h' bnd wind

end Flight

variable [Aperture] [Silo.Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [Saint] [ElemTheory] [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory]
variable {p₀ : Province} {g : Ensemble}
local notation "slow" => Calendar.slow

theorem led (hp : p₀.OK) (hg : g.OK p₀) (hu : g.coupon.Upper slow) (pair : g.pair)
    (tolls : g.coupon.tolls τ)
    (market : ∀ {e : Ensemble}, e.OK p₀ → Market e.coupon slow)
    (peak_bound : ∀ z, peak z ≤ 0.24) :
    ∃ b, g.coupon.Points slow τ b ∧ g.coupon.Leads slow b ∧
      g.coupon.Reroutes p₀ b := by
  obtain ⟨b, pt, beam, clears⟩ := Saint.beam hp hg hu pair τ tolls
  have f : Flight g.coupon slow τ b := by
    refine ⟨⟨market hg, hu⟩, peak_bound, pt, ?_, beam, pair⟩
    intro v t φ
    have hi := hg.z.fair.bias_nonneg (vec4 v (t*slow) φ 0)
    change 0 ≤ (g.z.b.ledger v).graze.a (t*slow/slow) φ at hi
    rwa [mul_div_cancel_right₀ t Calendar.tag_slow.pos.ne'] at hi
  refine ⟨b, pt, f.leads, ?_⟩
  intro stage hs turn v z h
  exact f.route h (market hs.solo) (hs.hall.trans hg.y.hall.symm)
    (turn v) (clears _ hs v z h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
