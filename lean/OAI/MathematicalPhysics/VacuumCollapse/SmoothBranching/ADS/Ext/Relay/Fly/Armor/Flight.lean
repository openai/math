module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Incidence.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Melt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Bridle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationSubstitution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericSelect

/-!
# Dispatch calculus

Making the schedule and angular haze for nominal flights.
We work from pointwise data for travel, angular center and aperture,
on a region with some room. Rather than requiring smoothness, we
use liftability and stability under small perturbations. We
'melt' the schedule, study the clock for geodesic travel, and provide rules for certifying flights
and checking angular illumination with small uncertainties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Set Silo Silo.Incidence

variable [Zoom]

/-! ## Normalization -/

@[expose] def yaw (q : KV 3) := (krad q)⁻¹ • q

section
variable {q q' : KV 3} {r p : ℝ}

theorem yaw_of_unit (h : q ⬝ᵥ q = 1) : yaw q = q := by
  rw [yaw, krad_eq_one.mpr h, inv_one, one_smul]

theorem yaw_smul (q : KV 3) {c : K} (hc : 0 < c) : yaw (c • q) = yaw q := by
  rw [yaw, yaw, krad_smul, abs_of_pos hc, mul_inv_rev, mul_smul, inv_smul_smul₀ hc.ne']

theorem krad_yaw (hq : q ≠ 0) : krad (yaw q) = 1 := by
  have h := krad_pos_iff.mpr hq
  rw [yaw, krad_smul, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

theorem unyaw (q : KV 3) : krad q • yaw q = q := by
  by_cases h : q = 0
  · rw [h, krad_zero, zero_smul]
  · exact smul_inv_smul₀ (krad_pos_iff.mpr h).ne' _

theorem price_yaw (q : KV 3) : Price 0 (yaw q) := by
  by_cases h : q = 0
  · rw [h, yaw, smul_zero]
    exact .zero
  rw [← price_krad_iff, krad_yaw h]
  exact .one

theorem yaw_lip (hq : Low r q) (h : Price p (q' - q)) : Price (p-r) (yaw q' - yaw q) := by
  have hh := h.krad_sub.sub_symm.smul (price_yaw q')
  rw [sub_smul, unyaw, add_zero] at hh
  have hp : Price p (krad q • (yaw q' - yaw q)) := by
    rw [smul_sub, unyaw]
    exact hh.sub_trans h
  have hs := hq.krad.inv.smul hp
  rwa [inv_smul_smul₀ hq.krad.ne_zero, add_comm, ← sub_eq_add_neg] at hs

theorem arc_yaw [ArcTheory] [ElemTheory] {f : K → KV 3} (hf : Arc f)
    (hp : ∀ t ∈ delta, ExactPrice 0 (f t)) :
    Arc (fun t => yaw (f t)) := by
  have hs t (ht : t ∈ delta) : ExactPrice 0 (f t ⬝ᵥ f t) := by
    rw [← krad_sq]
    simpa only [mul_zero] using (hp t ht).krad.pow 2
  have ha : Arc (fun t => f t ⬝ᵥ f t) :=
    Arc.sum (fun i _ => (hf.apply i).mul (hf.apply i))
  have hr : Arc (fun t => krad (f t)) := by
    simp only [krad_def]
    exact ha.sqrt (hs _ zero_mem_delta).low
      (fun t ht => (hs t ht).price.sub (hs _ zero_mem_delta).price)
  exact (hr.inv (fun t ht => (hp t ht).krad.price) (hp _ zero_mem_delta).krad.low).smul hf

theorem lifts_krad {A R : Type} [Reps A R] {f : A → KV 3} {S} (hf : LiftsOn f S) :
    LiftsOn (fun x => krad (f x)) S := by
  simp only [krad_def]
  exact LiftsOn.sqrt (LiftsOn.sum fun i _ => (hf.apply i).mul (hf.apply i))

theorem lifts_yaw {A R : Type} [Reps A R] {f : A → KV 3} {S} (hf : LiftsOn f S)
    (hne : ∀ x ∈ S, f x ≠ 0) :
    LiftsOn (fun x => yaw (f x)) S :=
  ((lifts_krad hf).inv fun x hx => (krad_pos_iff.mpr (hne x hx)).ne').smul hf

end

/-! ## Conic smoothing -/

abbrev Site := K × K4
abbrev Airspace := Site × KV 3

@[expose] def aim (v : K) (z : Plate.Pt K) : Airspace := ((v, z.1), yaw z.2)

def gloss (w : ℝ) (f : Airspace → K) : Plate.Family K :=
  fun v z => Act.melt w f (aim v z)

@[expose] def advance (vs t : K) (x : Site) : Site :=
  (x.1 + vs, x.2 + Pi.single 0 t)

section

variable [IntegrationTheory] [GenericTheory]
variable {w : ℝ} {f : Airspace → K} {v : K} {z : Plate.Pt K}

theorem gloss_mem (hf : Lifts f) {a b}
    (h : ∀ y, Price w (y - aim v z) → f y ∈ Icc a b) :
    gloss w f v z ∈ Icc a b :=
  Act.Melt.mem hf h

theorem gloss_eq (hf : Lifts f) {c}
    (h : ∀ y, Price w (y - aim v z) → f y = c) :
    gloss w f v z = c :=
  Act.Melt.eq hf h

theorem gloss_period {vs t : K} (hf : Lifts f)
    (he : ∀ x, f (advance vs t x.1, x.2) = f x) :
    Plate.Holds (gloss w f) vs t := by
  intro v z _
  refine Act.Melt.turn hf (fun y => y) .id (fun _ _ => rfl)
    Function.surjective_id (fun _ => rfl) fun y _ => ?_
  refine Eq.trans ?_ (he _)
  unfold aim advance Plate.shift
  simp only [Prod.fst_add, Prod.snd_add, add_assoc]
  rfl

theorem gloss_price {p : ℝ} {c} (hf : Lifts f)
    (h : ∀ y, Price w (y - aim v z) → Price p (f y - c)) :
    Price p (gloss w f v z - c) := by
  rw [price_mon_all_iff]
  intro q hq
  obtain ⟨r, hqr, hr⟩ := exists_between hq
  have mem (x : K) :
      |x - c| ≤ mon r ↔ x ∈ Icc (-mon r + c) (mon r + c) := by
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, mem_Icc]
  refine price_mon_all_iff.mp (Price.of_mon ((mem _).mpr (gloss_mem hf ?_))) q hqr
  exact fun y hy => (mem _).mp (price_mon_all_iff.mp (h y hy) _ hr).le

omit [IntegrationTheory] [GenericTheory] in
private theorem aim_maps {x y : K × Plate.Pt K} (hx : x ∈ Plate.familyBand)
    (hd : y ∈ disc w x) :
    aim y.1 y.2 ∈ disc w (aim x.1 x.2) := by
  obtain ⟨r, hwr, hr⟩ := mem_disc.mp hd
  have hp := yaw_lip (Plate.mem_band.mp hx).low hr.snd.snd
  rw [sub_zero] at hp
  exact ⟨r, hwr, (hr.fst.pair hr.snd.fst).pair hp⟩

theorem gloss_joint [ElemTheory] [ArcTheory] (hf : Lifts f)
    (hw : 0 ≤ w) (hp : ∀ y, Price (-w) (f y)) :
    Plate.Joint0 w (gloss w f) where
  nonneg := hw
  conic v z _ r hr := by
    unfold gloss aim Plate.zoom
    simp only [yaw_smul _ hr]
  hol x hx g hg hm :=
    (Act.Melt.uniform hf w).hol (aim x.1 x.2)
      ((hg.fst.pair hg.snd.fst).pair
        (arc_yaw hg.snd.snd fun _ ht => Plate.disc_subset_band hx hw (mem_disc.mp (hm ht)).snd))
      (fun _ ht => aim_maps hx (hm ht))
  lifts :=
    (Act.Melt.uniform hf w).lifts.comp
      ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair
        (lifts_yaw LiftsOn.id.snd.snd fun _ hx => Plate.ne_zero_of_mem_band hx))
      (mapsTo_univ ..)
  paid v z _ := by
    rw [← sub_zero (gloss _ _ _ _)]
    exact gloss_price hf (fun y _ => by rw [sub_zero]; exact hp y)

end

/-! ## Radar

The data used to make a plan. The travel and aperture fields are
valid where the mark is at least `-6`. The mark will be defined to be
at least 4 wherever we need angular clearance.
-/

structure Radar where
  mark : Site → K
  trip : Site → K
  ray : Site → KV 3
  radius : Site → K

namespace Radar

@[expose] def zone (r : Radar) : Set Site := {x | -6 ≤ r.mark x}

structure Sound (w : ℝ) (r : Radar) : Prop where
  width : 0 < w
  mark : Lifts r.mark
  trip : LiftsOn r.trip r.zone
  ray : LiftsOn r.ray r.zone
  radius : LiftsOn r.radius r.zone
  time {x} : x ∈ r.zone → r.trip x ∈ Icc 0 (mon (-w))
  pos {x} : x ∈ r.zone → 0 < r.radius x
  low {x} : x ∈ r.zone → Low (w/4) (r.radius x)
  stable {x y} : 0 ≤ r.mark x → Price w (y - x) →
    |r.mark y - r.mark x| ≤ 1 ∧
    Price (w/2) (r.trip y - r.trip x) ∧ Price (w/2) (r.ray y - r.ray x) ∧
    Price (w/2) (r.radius y - r.radius x)

/-- Where haze is possible and which times may be release
times (the price error here will easily fit the intended destination). -/
structure Contact (w : ℝ) (r : Radar) (x : Site) (ξ : KV 3) (τ : K) : Prop where
  marked : 0 ≤ r.mark x
  time : Price (w/2) (τ - r.trip x)
  angle {p} : ExactPrice p (r.radius x) → Price p (ξ - r.ray x)

@[expose] def Period (r : Radar) (vs t : K) : Prop :=
  ∀ x, x ∈ r.zone ∨ advance vs t x ∈ r.zone →
    r.mark (advance vs t x) = r.mark x ∧
    r.trip (advance vs t x) = r.trip x ∧
    r.ray (advance vs t x) = r.ray x ∧
    r.radius (advance vs t x) = r.radius x

private def clamp (s : K) := max 0 (min 1 s)

private def fog (r : Radar) (y : Airspace) : K :=
  clamp (min (r.mark y.1 - 1) (2 - krad (y.2 - r.ray y.1) / r.radius y.1))

private def go (r : Radar) (y : Airspace) : K :=
  clamp (r.mark y.1 + 2) * r.trip y.1

abbrev Region := K → Set (Plate.Pt K)

/-- Smoothed schedule and haze. -/
def plan (r : Radar) (w : ℝ) (route waste : Region) : Plan where
  haze := gloss w r.fog
  τ := gloss w r.go
  l := mon w
  T := mon (-w) + mon w
  route := route
  waste := waste

variable {w : ℝ} {r : Radar} {x : Site} {y : Airspace}
variable {route waste : Region}

theorem plan_route : (r.plan w route waste).route = route := by exact Eq.refl _
theorem plan_waste : (r.plan w route waste).waste = waste := by exact Eq.refl _

theorem zone_of_marked (hx : 0 ≤ r.mark x) : x ∈ r.zone := le_trans (by norm_num) hx

/-! ## Properties of the rough functions -/

private theorem clamp_mem (s : K) : clamp s ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem clamp_high {s : K} (hs : 1 ≤ s) : clamp s = 1 := by
  rw [clamp, min_eq_left hs, max_eq_right zero_le_one]

private theorem clamp_low {s : K} (hs : s ≤ 0) : clamp s = 0 :=
  max_eq_left ((min_le_right ..).trans hs)

private theorem go_low (hy : r.mark y.1 ≤ -2) : r.go y = 0 := by
  rw [go, clamp_low (le_neg_iff_add_nonpos_right.mp hy), zero_mul]

private theorem quiet (hy : r.mark y.1 ≤ -2) : r.fog y = 0 ∧ r.go y = 0 :=
  ⟨clamp_low ((min_le_left ..).trans (sub_nonpos.mpr (hy.trans (by norm_num)))), go_low hy⟩

private theorem go_high (hy : -1 ≤ r.mark y.1) : r.go y = r.trip y.1 := by
  rw [go, clamp_high ((by norm_num : (1:K) ≤ -1+2).trans (add_le_add hy le_rfl)), one_mul]

private theorem fog_pos (hy : r.fog y ≠ 0) :
    1 < r.mark y.1 ∧ krad (y.2 - r.ray y.1) / r.radius y.1 < 2 := by
  unfold fog at hy
  rw [← sub_pos, ← sub_pos (a := 2), ← lt_min_iff]
  exact lt_of_not_ge (fun h => hy (clamp_low h))

private theorem go_mem (h : Sound w r) (y : Airspace) :
    r.go y ∈ Icc 0 (mon (-w)) := by
  rcases le_total (r.mark y.1) (-2) with hy|hy
  · rw [go_low hy]
    exact left_mem_Icc.mpr (mon_pos _).le
  obtain ⟨lo, hi⟩ := h.time (x := y.1) (le_trans (by norm_num) hy)
  exact ⟨mul_nonneg (clamp_mem _).1 lo,
    (mul_le_of_le_one_left lo (clamp_mem _).2).trans hi⟩

private theorem lifts_glue (h : Sound w r)
    {f : Airspace → K} (hf : LiftsOn f {y | y.1 ∈ r.zone})
    (hq : ∀ {y}, r.mark y.1 ≤ -2 → f y = 0) : Lifts f := by
  have hm : Lifts (fun y : Airspace => r.mark y.1) :=
    h.mark.comp LiftsOn.id.fst (mapsTo_univ ..)
  apply LiftsOn.glue₂ (DetectOn.lt (.const (-6)) hm) (DetectOn.lt hm (.const (-2)))
  · intro y _
    exact or_iff_not_imp_left.mpr fun h => (not_lt.mp h).trans_lt (by norm_num)
  · exact hf.mono (fun _ hy => hy.2.le)
  · exact (LiftsOn.const _).congr (fun _ hy => (hq hy.2.le).symm)

private theorem lifts_clamp {f : Airspace → K} {U}
    (hf : LiftsOn f U) : LiftsOn (fun y => clamp (f y)) U :=
  (LiftsOn.const _).max ((LiftsOn.const _).min hf)

private theorem lifts_go (h : Sound w r) : Lifts r.go :=
  lifts_glue h
    ((lifts_clamp ((h.mark.comp LiftsOn.id.fst (mapsTo_univ ..)).add (.const _))).mul
      (h.trip.comp LiftsOn.id.fst (fun _ hy => hy))) go_low

private theorem lifts_fog (h : Sound w r) : Lifts r.fog := by
  refine lifts_glue h ?_ (fun hy => (quiet hy).1)
  let A : Set Airspace := {y | y.1 ∈ r.zone}
  have hm : MapsTo Prod.fst A r.zone := fun _ hy => hy
  refine lifts_clamp (((h.mark.comp LiftsOn.id.fst (mapsTo_univ ..)).sub (.const _)).min
    ((LiftsOn.const _).sub ?_))
  exact (lifts_krad (LiftsOn.id.snd.sub (h.ray.comp LiftsOn.id.fst hm))).div
    (h.radius.comp LiftsOn.id.fst hm) (fun _ hy => (h.pos hy).ne')

private theorem adv {vs t} (hp : r.Period vs t) (y : Airspace) :
    r.fog (advance vs t y.1, y.2) = r.fog y ∧ r.go (advance vs t y.1, y.2) = r.go y := by
  by_cases hy : y.1 ∈ r.zone ∨ advance vs t y.1 ∈ r.zone
  · obtain ⟨a, b, c, d⟩ := hp _ hy
    simp only [fog, go, a, b, c, d, and_self]
  push Not at hy
  have aux (z : Airspace) (hz : z.1 ∉ r.zone) : _ :=
    quiet (r := r) (y := z) ((not_le.mp hz).le.trans (by norm_num))
  obtain ⟨f, g⟩ := aux y hy.1
  rw [f, g]
  exact aux _ hy.2

/-! ## Smoothed plan -/

namespace Sound

variable [IntegrationTheory] [GenericTheory]
variable {v : K} {z : Plate.Pt K}

theorem range (h : Sound w r) :
    (r.plan w route waste).haze v z ∈ Icc 0 1 :=
  gloss_mem (lifts_fog h) (fun _ _ => clamp_mem _)

theorem period (h : Sound w r) {vs t} (hp : r.Period vs t) :
    Plate.Holds (r.plan w route waste).haze vs t ∧ Plate.Holds (r.plan w route waste).τ vs t :=
  ⟨gloss_period (lifts_fog h) (fun _ => (adv hp _).1),
   gloss_period (lifts_go h) (fun _ => (adv hp _).2)⟩

theorem beacon (h : Sound w r) (hm : 4 ≤ r.mark (v, z.1))
    {p} (hp : ExactPrice p (r.radius (v, z.1)))
    (he : High p (yaw z.2 - r.ray (v, z.1))) :
    (r.plan w route waste).haze v z = 1 := by
  refine gloss_eq (lifts_fog h) (fun y hy => ?_)
  have hf : Price w (y.1 - (v, z.1)) := hy.fst
  have hm0 := le_trans (by norm_num : (0:K) ≤ 4) hm
  obtain ⟨hm', -, hd, hr⟩ := h.stable hm0 hf
  have hhi : 1 ≤ r.mark y.1 - 1 :=
    le_sub_iff_add_le.mpr (le_trans (by norm_num)
      ((add_le_add (le_refl (-1)) hm).trans (le_sub_iff_add_le.mp (abs_le.mp hm').1)))
  have hy0 := le_trans (by norm_num) (le_sub_iff_add_le.mp hhi) (a := 0)
  have hypos := h.pos (zone_of_marked hy0)
  have hl := hp.price.le (h.low (zone_of_marked hm0))
  have hw := h.width
  have hl2 : p < w/2 := by linarith only [hl, hw]
  have hb : High p (y.2 - yaw z.2) :=
    hy.snd.high (by linarith only [hl, hw])
  have hs := (hb.sub_trans he).sub_trans (hd.high hl2).sub_symm
  have hr' := hp.add (hr.high hl2)
  rw [add_sub_cancel] at hr'
  have hk := hs.krad.abs_lt hr'.low
  rw [abs_of_pos hypos] at hk
  refine clamp_high (le_min hhi ?_)
  rw [le_sub_comm, show (2:K)-1=1 by norm_num, div_le_one hypos]
  exact (le_abs_self _).trans hk.le

private theorem trip_close (h : Sound w r) (hm : 0 ≤ r.mark (v, z.1)) :
    Price (w/2) ((r.plan w route waste).τ v z - r.trip (v, z.1)) := by
  refine gloss_price (lifts_go h) (fun y hy => ?_)
  have hf : Price w (y.1 - (v, z.1)) := hy.fst
  obtain ⟨hm', hτ, -⟩ := h.stable hm hf
  rw [go_high (((abs_le.mp hm').1).trans (sub_le_self _ hm))]
  exact hτ

theorem contact (h : Sound w r) (hp : 0 < (r.plan w route waste).haze v z)
    {τ} (ht : (r.plan w route waste).releases v z τ) :
    Contact w r (v, z.1) (yaw z.2) τ := by
  obtain ⟨y, hy, hf⟩ : ∃ y, Price w (y - aim v z) ∧ r.fog y ≠ 0 := by
    by_contra! hn
    exact hp.ne' (gloss_eq (lifts_fog h) hn)
  obtain ⟨hm, hd⟩ := fog_pos hf
  have hy0 := zero_le_one.trans hm.le
  have hy' : Price w ((v, z.1) - y.1) := hy.fst.sub_symm
  obtain ⟨hm', -, hr, hb⟩ := h.stable hy0 hy'
  have hm0 : 0 ≤ r.mark (v, z.1) :=
    (neg_add_cancel (1:K)).symm.trans_le ((add_le_add (le_refl _) hm.le).trans
      (le_sub_iff_add_le.mp (abs_le.mp hm').1))
  have hw2 : w/2 ≤ w := half_le_self h.width.le
  refine ⟨hm0, ?_, ?_⟩
  · exact (((Price.mon w).of_le (sub_nonneg.mpr ht.1) (sub_le_iff_le_add'.mpr ht.2)).mono hw2).sub_trans
      (trip_close h hm0)
  · intro p he
    have hl : p ≤ w/2 :=
      (he.price.le (h.low (zone_of_marked hm0))).trans (by linarith only [h.width])
    have hyp := he.price.sub (hb.mono hl)
    rw [sub_sub_cancel] at hyp
    have hp2 := (Price.ofNat 2).mul hyp
    rw [zero_add] at hp2
    have hk := hp2.of_le (krad_nonneg _) ((div_lt_iff₀ (h.pos (zone_of_marked hy0))).mp hd).le
    have hb' : Price w (y.2 - yaw z.2) := hy.snd
    exact ((hb'.sub_symm.mono (hl.trans hw2)).sub_trans (price_krad_iff.mp hk)).sub_trans
      (hr.sub_symm.mono hl)

theorem permit [ElemTheory] [ArcTheory] (h : Sound w r) {N : Plate.Family K}
    (fly : ∀ v z, z ∈ Plate.band →
      (∀ τ, (r.plan w route waste).releases v z τ →
        Contact w r (v, z.1) (yaw z.2) τ) →
      ∀ t, 0 ≤ t → (∃ τ, t ≤ τ ∧ (r.plan w route waste).releases v z τ) →
        Nonempty (Flight w N (r.plan w route waste) v z t)) :
    Permit w N (r.plan w route waste) where
  pos := h.width
  haze := gloss_joint (lifts_fog h) h.width.le (fun _ =>
    (Price.one.mono (neg_nonpos.mpr h.width.le)).of_le (clamp_mem _).1 (clamp_mem _).2)
  schedule := gloss_joint (lifts_go h) h.width.le (fun _ =>
    (Price.mon _).of_le (go_mem h _).1 (go_mem h _).2)
  l_pos := mon_pos _
  l_low := (ExactPrice.mon _).low
  l_price := (Price.mon _).mono (neg_le_self h.width.le)
  T_pos := add_pos (mon_pos _) (mon_pos _)
  T_price := (Price.mon _).add ((Price.mon _).mono (neg_le_self h.width.le))
  schedule_ok v z _ _ := by
    obtain ⟨lo, hi⟩ := gloss_mem (w := w) (v := v) (z := z) (lifts_go h) (fun _ _ => go_mem h _)
    exact ⟨lo, add_le_add hi le_rfl⟩
  flight v z hz hp t ht := fly v z hz (fun _ => h.contact hp) t ht.1
    ⟨_, ht.2, le_add_of_nonneg_right (mon_pos _).le, le_rfl⟩

end Sound
end Radar

end

/-!
# Nominal flights along geodesics

A segment giving a nominal flight, including the change
of clock calculation.
-/

open ZoomCalc Geod DSL Set Filter Silo Silo.Incidence
open ZoomCalc.Cart (size)

variable [Zoom]

/-! ## Reclocking -/

private theorem dif_adjust {f y : K → K} {s t m d : K}
    (hf : HasDifZ f (y s) 1 d) (hd : d ≠ 0) (hm : 0 < m)
    (he : ∀ᶠ u in puncturedZ 0,
      f (y (s+u)) - f (y s) = t*u ∧ m * |y (s+u) - y s| ≤ |t*u|) :
    HasDifZ y s 1 (t / d) := by
  let z u := y (s + u) - y s
  have lim : LimZ (puncturedZ 0) z 0 := by
    have l := (LimZ.const (t / m)).mul (LimZ.punctured (x := 0))
    rw [mul_zero] at l
    intro p
    filter_upwards [l p, he] with u hp hu
    apply hp.of_abs_le
    rw [sub_zero, sub_zero, div_mul_eq_mul_div, abs_div, abs_of_pos hm, le_div_iff₀' hm]
    exact hu.2
  have lh := hf.limZ_slopeZ.comp lim.tendsto
  rw [div_eq_mul_inv, hasDifZ_iff_limZ]
  apply ((LimZ.const t).mul (lh.inv hd)).congr
  obtain ⟨p, hp⟩ := exists_low hd
  filter_upwards [he, lh.eventually_low hp, eventually_ne_puncturedZ] with u hu hdu hne
  simp only [smul_eq_mul, mul_one]
  have hh := smul_slopeZ f (y s) 1 (z u)
  rw [smul_eq_mul, smul_eq_mul, mul_one, show y s + z u = _ from add_sub_cancel _ _, hu.1] at hh
  change _ = _ * z u
  field_simp [hne, hdu.ne_zero]
  rw [← hh, mul_comm]

/-- A clock running between two speeds. -/
structure Tempo (f d : K → K) (a b m M : K) : Prop where
  ordered : a ≤ b
  pos : 0 < m
  lifts : LiftsOn f (Icc a b)
  dif {r} : r ∈ Icc a b → HasDifZ f r 1 (d r)
  speed {r} : r ∈ Icc a b → d r ∈ Icc m M

section
variable [IntegrationTheory]

namespace Tempo

variable {f d : K → K} {a b m M : K}

theorem bounds (h : Tempo f d a b m M) {x y} (hx : a ≤ x) (hy : y ≤ b) (hlt : x ≤ y) :
    m * (y-x) ≤ f y - f x ∧ f y - f x ≤ M * (y-x) := by
  rcases hlt.eq_or_lt with rfl|hlt
  · simp
  have hs := Icc_subset_Icc hx hy
  obtain ⟨z, hz, e⟩ := mean_valueZ hlt (h.lifts.mono hs) (f' := d)
    (fun _ hz => h.dif (hs (Ioo_subset_Icc_self hz)))
  obtain ⟨lo, hi⟩ := h.speed (hs (Ioo_subset_Icc_self hz))
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr hlt.le),
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hlt.le)⟩

theorem strictMono (h : Tempo f d a b m M) : StrictMonoOn f (Icc a b) :=
  fun _ hx _ hy hlt => sub_pos.mp
    ((mul_pos h.pos (sub_pos.mpr hlt)).trans_le (h.bounds hx.1 hy.2 hlt.le).1)

theorem lower (h : Tempo f d a b m M) {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    m * |y - x| ≤ |f y - f x| := by
  rcases le_total x y with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h.bounds hx.1 hy.2 hle).1.trans (le_abs_self _)
  · rw [abs_sub_comm y, abs_sub_comm (f y), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (h.bounds hy.1 hx.2 hle).1.trans (le_abs_self _)

omit [IntegrationTheory] in
private theorem inside {s : K} (hs : s ∈ Ioo 0 1) :
    ∀ᶠ u in puncturedZ 0, s + u ∈ Icc 0 1 := by
  have hm := lt_min hs.1 (sub_pos.mpr hs.2)
  obtain ⟨p, hp⟩ := exists_low hm.ne'
  apply Eventually.filter_mono puncturedZ_le
  filter_upwards [eventually_high_nhdsZ p] with u hu
  have lt := (hu.abs_lt hp).trans_eq (abs_of_pos hm)
  rw [sub_zero, lt_min_iff] at lt
  exact ⟨neg_le_iff_add_nonneg'.mp (abs_lt.mp lt.1).1.le,
    le_sub_iff_add_le'.mp (abs_lt.mp lt.2).2.le⟩

theorem reclock (h : Tempo f d a b m M) {t} (ht0 : 0 ≤ t) (ht : t ≤ f b - f a) :
    ∃ y : K → K, LiftsOn y (Icc 0 1) ∧ MapsTo y (Icc 0 1) (Icc a b) ∧
      y 0 = a ∧ f (y 1) - f a = t ∧
      ∀ s ∈ Ioo 0 1, HasDifZ y s 1 (t / d (y s)) := by
  have hx (s : K) (hs : s ∈ Icc 0 1) : ∃ r ∈ Icc a b, f r = f a + t*s := by
    rw [← uIcc_of_le h.ordered]
    refine intermediate_valueZ ?_ (Icc_subset_uIcc ⟨le_add_of_nonneg_right (mul_nonneg ht0 hs.1),
      le_sub_iff_add_le'.mp ((mul_le_of_le_one_right ht0 hs.2).trans ht)⟩)
    rw [uIcc_of_le h.ordered]
    exact h.lifts
  choose! y hy e using hx
  refine ⟨y, ?_, hy, h.strictMono.injOn (hy _ (left_mem_Icc.mpr zero_le_one))
    (left_mem_Icc.mpr h.ordered) ?_, ?_, ?_⟩
  · apply LiftsOn.solve (t := Icc a b) (f := fun s r => f r - (f a + t*s)) _ _ hy
    · intro s hs r hr
      rw [sub_eq_zero, ← e _ hs]
      exact ⟨h.strictMono.injOn hr (hy _ hs), congrArg f⟩
    · exact (h.lifts.comp LiftsOn.id.snd (fun _ hr => hr.2)).sub
        ((LiftsOn.const _).add ((LiftsOn.const _).mul LiftsOn.id.fst))
    · rw [← uIcc_of_le h.ordered, ← boxZ_set_k]
      exact (boxZ a b).compact_set
  · rw [e _ (left_mem_Icc.mpr zero_le_one), mul_zero, add_zero]
  · rw [e _ (right_mem_Icc.mpr zero_le_one), mul_one, add_sub_cancel_left]
  · intro s hs
    have hs' := Ioo_subset_Icc_self hs
    apply dif_adjust (h.dif (hy _ hs')) (h.pos.trans_le (h.speed (hy _ hs')).1).ne' h.pos
    filter_upwards [inside hs] with u hu
    have eq : f (y (s+u)) - f (y s) = t*u := by
      rw [e _ hu, e _ hs', mul_add, ← add_assoc, add_sub_cancel_left]
    rw [← eq]
    exact ⟨rfl, h.lower (hy _ hs') (hy _ hu)⟩

end Tempo

end

/-! ## Unit runs -/

@[expose] def clock (f : K → Phase K) (r : K) : K := (f r).1 0

@[expose] def speed (g : Background K) (e : K) (f : K → Phase K) (r : K) : K :=
  e * Geod.vel g (f r) 0

/-- Pointwise calibrations on scale `X`. -/
structure Calibration (g : Background K) (e X C : K) (z : Phase K) : Prop where
  time : e * Geod.vel g z 0 ∈ Icc (X/C) (C*X)
  momentum : size (ksp z.2) ∈ Icc (X/C) (C*X)
  null : quadForm (g z.1) z.2 = 0

/-- A unit run. -/
structure Run (g : Background K) (e X : K) (C : ℝ) (f : K → Phase K) (a b : K) : Prop where
  pos : 0 < X
  one_le : 1 ≤ C
  ordered : a ≤ b
  span : b - a ≤ 20
  lifts : LiftsOn f (Icc a b)
  dif {r} : r ∈ Icc a b → HasDifZ f r 1 (e • Geod.ham g (f r))
  calibrated {r} : r ∈ Icc a b → Calibration g e X (K.real C) (f r)

/-- Pointwise soft metric criterion. -/
structure Smooth (g : Background K) (X C : K) (x : K4) : Prop extends Here g x where
  bound (n : ℕ) : n ≤ 2 → ∀ v : Fin n → K4, size v ≤ 1 →
    X ^ n * size (iterZ n g x v) ≤ C

variable {g : Background K} {e X : K} {C : ℝ} {f : K → Phase K} {a b : K}

namespace Run

theorem posC (h : Run g e X C f a b) : 0 < K.real C :=
  (map_zero K.real).symm.trans_lt (K.real_strictMono (one_pos.trans_le h.one_le))

theorem tempo (h : Run g e X C f a b) :
    Tempo (clock f) (speed g e f) a b (X/K.real C) (K.real C * X) where
  ordered := h.ordered
  pos := div_pos h.pos h.posC
  lifts := h.lifts.fst.apply 0
  dif hr := (h.dif hr).fst.apply 0
  speed hr := (h.calibrated hr).time

theorem elapsed [IntegrationTheory] (h : Run g e X C f a b) {r} (hr : r ∈ Icc a b) :
    clock f r - clock f a ≤ (20 * K.real C) * X := by
  rw [mul_assoc, mul_comm (20:K)]
  exact (h.tempo.bounds le_rfl hr.2 hr.1).2.trans
    (mul_le_mul_of_nonneg_left ((sub_le_sub_right hr.2 a).trans h.span)
      (mul_pos h.posC h.pos).le)

end Run

theorem exact_of_comparison {p : ℝ} {u v : K} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u ≤ K.real C * v) (hvu : v ≤ K.real C * u)
    (hp : ExactPrice p u) : ExactPrice p v := by
  have pv := (Price.real C).mul hp.price
  rw [zero_add] at pv
  refine ⟨pv.of_le hv hvu, fun h => hp.low ?_⟩
  have lu := (Price.real C).mul_high h
  rw [zero_add] at lu
  exact lu.of_abs_le ((abs_of_nonneg hu).trans_le (huv.trans (le_abs_self _)))

section
open ZoomCalc.Cart
variable [GenericTheory]

private theorem exact_size {v : KV 3} :
    ExactPrice 0 (size v) ↔ ExactPrice 0 v := by
  exact ⟨fun h => ⟨price_size.mp h.price, fun a => h.low (high_size.mpr a)⟩,
    fun h => ⟨price_size.mpr h.price, fun a => h.low (high_size.mp a)⟩⟩

namespace Run

variable {k : K}

theorem comparison (h : Run g e X C f a b) (k : K) {r} (hr : r ∈ Icc a b) :
    size (rescale k (f r)).2 ≤ K.real C * (|k| * X) ∧
      |k| * X ≤ K.real C * size (rescale k (f r)).2 := by
  obtain ⟨lo, hi⟩ := (h.calibrated hr).momentum
  have eq : size (rescale k (f r)).2 = _ := size_smul k (ksp (f r).2)
  rw [eq, mul_left_comm (K.real C), mul_left_comm (K.real C)]
  exact ⟨mul_le_mul_of_nonneg_left hi (abs_nonneg _),
    mul_le_mul_of_nonneg_left ((div_le_iff₀' h.posC).mp lo) (abs_nonneg _)⟩

theorem band_iff (h : Run g e X C f a b) {r} (hr : r ∈ Icc a b) :
    rescale k (f r) ∈ Plate.band ↔ ExactPrice 0 (|k| * X) := by
  obtain ⟨hi, lo⟩ := h.comparison k hr
  have hn := mul_nonneg (abs_nonneg k) h.pos.le
  rw [Plate.mem_band, ← exact_size]
  exact ⟨exact_of_comparison (size_nonneg _) hn hi lo, exact_of_comparison hn (size_nonneg _) lo hi⟩

end Run

private theorem size_close {v w : KV 3} (hv : ExactPrice 0 v) (hw : High 0 (w - v)) :
    size w ≤ 2 * size v ∧ size v ≤ 2 * size w := by
  have aux {x y : KV 3} (hx : ExactPrice 0 x) (hy : High 0 (y - x)) : size y ≤ 2 * size x := by
    have h := (high_size.mpr hy).abs_lt (exact_size.mpr hx).low
    rw [abs_of_nonneg (size_nonneg x)] at h
    have add := size_add_le (y - x) x
    rw [sub_add_cancel] at add
    rw [two_mul]
    exact add.trans (add_le_add ((le_abs_self _).trans h.le) le_rfl)
  refine ⟨aux hv hw, aux ?_ ?_⟩
  · simpa only [add_sub_cancel] using hv.add hw
  · simpa only [neg_sub] using hw.neg

end

theorem Run.rescaled (h : Run g e X C f a b) (k : K) :
    LiftsOn (fun r => rescale k (f r)) (Icc a b) :=
  h.lifts.fst.pair ((LiftsOn.const _).smul (.pi fun i => h.lifts.snd.apply i.succ))

private theorem rescale_smul (k c : K) (z : Phase K) :
    rescale k (c • z) = c • rescale k z :=
  Prod.ext rfl (smul_comm k c (ksp z.2))

theorem Run.characteristic [Bridle] (h : Run g e X C f a b)
    {k r} (hk : k * e < 0) (hr : r ∈ Icc a b) (hg : Here g (f r).1) :
    HasDifZ (fun r => rescale k (f r)) r 1
      (speed g e f r • Plate.charVec (energy g) (rescale k (f r))) := by
  have hv := h.tempo.pos.trans_le (h.tempo.speed hr).1
  have neg : k * Geod.vel g (f r) 0 < 0 := by
    apply neg_of_mul_neg_left _ (sq_nonneg e)
    rw [pow_two, mul_mul_mul_comm, mul_comm (Geod.vel ..)]
    exact mul_neg_of_neg_of_pos hk hv
  rw [speed, mul_smul, ← Bridle.flow hg (h.calibrated hr).null neg, ← rescale_smul]
  have hd := h.dif hr
  apply hd.fst.pair
  refine HasDifZ.const_smul ?_ k
  exact hasDifZ_pi_iff.mpr fun i => hd.snd.apply i.succ

variable [Bridle] [GenericTheory] [IntegrationTheory]

theorem Run.soft (h : Run g e X C f a b)
    (D : ℝ) {k t} (hk : ExactPrice 0 (|k| * X))
    (ht0 : 0 ≤ t) (ht : t ≤ clock f b - clock f a) :
    let P := |k| * X
    ∃ S : ℝ, ∀ r ∈ Icc a b, ∀ x ∈ disc 0 (rescale k (f r)),
      Smooth g X (K.real D) x.1 →
      ∀ u, size u ≤ 1 →
        size (units X⁻¹ P⁻¹ (t • difZ (Plate.charVec (energy g)) x (units X P u))) ≤ K.real S := by
  intro P
  have hp : 0 < P :=
    lt_of_le_of_ne (mul_nonneg (abs_nonneg _) h.pos.le) hk.low.ne_zero.symm
  let L := max (20 * C) D
  have hc20 : 20 * K.real C ≤ K.real L := by
    have hl : 20 * C ≤ L := le_max_left ..
    simpa only [map_mul, map_ofNat] using K.real_strictMono.monotone hl
  have hc : 2 * K.real C ≤ K.real L :=
    (mul_le_mul_of_nonneg_right (by norm_num) h.posC.le).trans hc20
  have hd := K.real_strictMono.monotone (show D ≤ L from le_max_right ..)
  obtain ⟨S, hS⟩ := Bridle.soft L
  refine ⟨S, fun r hr x hx hs => ?_⟩
  obtain ⟨ux, lx⟩ := size_close ((h.band_iff hr).mpr hk) (mem_disc.mp hx).snd
  obtain ⟨up, lp⟩ := h.comparison k hr
  refine hS _ _ _ _ _ hs.toHere h.pos hp ?_ (fun n hn v hv => (hs.bound n hn v hv).trans hd) ?_ ?_
  · rw [abs_of_nonneg ht0]
    exact (ht.trans (h.elapsed (right_mem_Icc.mpr h.ordered))).trans
      (mul_le_mul_of_nonneg_right hc20 h.pos.le)
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc hp.le)
    rw [mul_assoc]
    exact ux.trans (mul_le_mul_of_nonneg_left up zero_le_two)
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc (Cart.size_nonneg _))
    rw [mul_assoc, mul_left_comm]
    exact lp.trans (mul_le_mul_of_nonneg_left lx h.posC.le)

/-! ## Certifying a flight -/

omit [Bridle] [GenericTheory] [IntegrationTheory] in
private theorem units_price {P : K} {p : ℝ} {u : Plate.Pt K} (hx : Price p X) (hp : Price p P)
    (hu : Price 0 u) : Price p (units X P u) :=
  ((hx.smul hu.fst).pair (hp.smul hu.snd)).mono (add_zero p).ge

/-- Flight certificate from a unit run, given time coverage and
control along the run. -/
theorem Run.certify (h : Run g e X C f a b)
    {N : Plate.Family K} {π : Plan} {v} (hN : N v = energy g)
    {z} (hz : z ∈ Plate.band) {k} (hk : k * e < 0)
    {w c d : ℝ} (hc : 0 < c) (hd : 10 * c ≤ d) (hw : d ≤ w)
    (hx : Price (-c) X) (hl : Low c X)
    (start : Price (d + 5*c) (z - rescale k (f a)))
    (D : ℝ) (tube : ∀ r ∈ Icc a b, rescale k (f r) ∈ Plate.band →
      ∀ x ∈ disc d (rescale k (f r)),
        Smooth g X (K.real D) x.1 ∧ x ∈ π.route v ∧
        (π.releases v z (clock f r - clock f a) → x ∈ π.waste v))
    {t} (ht0 : 0 ≤ t) (ht : t ≤ clock f b - clock f a) :
    Nonempty (Flight w N π v z t) := by
  obtain ⟨y, l, m, i, j, dif⟩ := h.tempo.reclock ht0 ht
  let P := |k| * X
  have hd0 : 0 ≤ d := (mul_nonneg (by norm_num) hc.le).trans hd
  have p : ExactPrice 0 P := by
    apply (h.band_iff (left_mem_Icc.mpr h.ordered)).mp
    apply Plate.disc_subset_band hz (@le_refl ℝ _ 0)
    rw [mem_disc, ← neg_sub]
    exact (start.high (by positivity)).neg
  have band s (hs : s ∈ Icc (0 : K) 1) := (h.band_iff (m hs)).mpr p
  have control s (hs : s ∈ Icc (0 : K) 1) := tube _ (m hs) (band _ hs)
  refine ⟨{
    ξ := fun s => rescale k (f (y s))
    J := fun _ => units X P
    Ji := fun _ => units X⁻¹ P⁻¹
    J' := fun _ => 0
    c := c
    d := d
    c_pos := hc
    radius_pos := hd
    radius_le := hw
    starts := by rw [i]; exact start
    flies := ?_
    lifts := (h.rescaled k).comp l m
    band := band
    routes := fun _ hs _ he => (control _ hs _ he).2.1
    wastes := fun hrel _ he => (control _ (right_mem_Icc.mpr zero_le_one) _ he).2.2
      (by rw [j]; exact hrel)
    left := fun _ _ u => Prod.ext (inv_smul_smul₀ h.pos.ne' u.1)
      (inv_smul_smul₀ p.low.ne_zero u.2)
    right := fun _ _ u => Prod.ext (smul_inv_smul₀ h.pos.ne' u.1)
      (smul_inv_smul₀ p.low.ne_zero u.2)
    price_J := fun _ _ _ => units_price hx (p.price.mono (neg_nonpos.mpr hc.le))
    price_Ji := fun _ _ _ => units_price hl.inv (p.low.mono hc.le).inv
    dif_J := fun _ _ _ => .const _
    lifts_J := fun _ => .const _
    lifts_J' := fun _ => .const _
    lifts_Ji := fun _ => .const _
    soft := ?_
  }⟩
  · intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hg := (control s hs' _ mem_disc_self).1.toHere
    rw [hN]
    apply ((h.characteristic hk (m hs') hg).comp_k (dif s hs)).congr_value
    have hpos := h.tempo.pos.trans_le (h.tempo.speed (m hs')).1
    rw [← mul_smul, div_mul_cancel₀ _ hpos.ne']
  · obtain ⟨S, hS⟩ := h.soft D p ht0 ht
    refine ⟨S, fun s hs x he u hu => ?_⟩
    rw [hN, LinearMap.zero_apply, sub_zero]
    exact hS _ (m hs) _ (disc_anti hd0 he) (control s hs x he).1 _ hu

/-! ## Reading the radar on a run -/

@[expose] def future (e : K) (z : Phase K) : K4 := (-e) • z.2

@[expose] def facing (e : K) (z : Phase K) : KV 3 := yaw (ksp (future e z))

namespace Run

omit [Bridle] [IntegrationTheory] in
private theorem match_momentum (h : Run g e X C f a b)
    {z} (hz : z ∈ Plate.band) (hza : (f a).1 = z.1)
    {p} (ha : Price p (yaw z.2 - facing e (f a))) :
    ∃ k, k * e < 0 ∧
      Price p (z - rescale k (f a)) ∧
      ∀ r, yaw (rescale k (f r)).2 = facing e (f r) := by
  have ca := h.calibrated (left_mem_Icc.mpr h.ordered)
  have ne : e ≠ 0 := left_ne_zero_of_mul (h.tempo.pos.trans_le ca.time.1).ne'
  let q := ksp (future e (f a))
  have hq : q ≠ 0 := by
    have pos := h.tempo.pos.trans_le ca.momentum.1
    refine smul_ne_zero (neg_ne_zero.mpr ne) (fun hz => ?_)
    change ksp (f a).2 = 0 at hz
    rw [hz, Cart.size_zero] at pos
    exact lt_irrefl _ pos
  let u := krad z.2 * (krad q)⁻¹
  have hu : 0 < u := mul_pos (krad_pos_iff.mpr (Plate.ne_zero_of_mem_band hz))
    (inv_pos.mpr (krad_pos_iff.mpr hq))
  refine ⟨u * (-e), ?_, ?_, ?_⟩
  · rw [mul_assoc, neg_mul]
    exact mul_neg_of_pos_of_neg hu (neg_neg_of_pos (mul_self_pos.mpr ne))
  · have hp := (Plate.mem_band.mp hz).price.krad.smul ha
    rw [zero_add, smul_sub, unyaw, facing, yaw, ← mul_smul] at hp
    change Price p (z.1 - (f a).1, z.2 - (u * -e) • ksp (f a).2)
    rw [mul_smul, hza, sub_self]
    exact Price.zero.pair hp
  · intro r
    unfold rescale
    simp only [mul_smul]
    exact yaw_smul _ hu

omit [Bridle] [GenericTheory] in
private theorem clock_diff (h : Run g e X C f a b)
    {c p : ℝ} (hl : Low c X)
    {r s} (ha : a ≤ r) (hrs : r ≤ s) (hb : s ≤ b) (hd : Low p (s - r))
    {ε} (he : High (c+p) ε) :
    ε ≤ clock f s - clock f r := by
  have hm := hl.div (Price.real C) h.posC.ne'
  rw [sub_zero] at hm
  have lt := he.abs_lt (hm.mul hd)
  rw [abs_of_nonneg (mul_nonneg h.tempo.pos.le (sub_nonneg.mpr hrs))] at lt
  exact (le_abs_self _).trans (lt.le.trans (h.tempo.bounds ha hb hrs).1)

open Radar

/-- Use when proving `Radar.Sound.permit`. Here `s` is the
scheduled end, `[s₀, b]` a larger terminal interval for waste. -/
theorem radar (h : Run g e X C f a b)
    {w : ℝ} {R : Radar} {route waste : Region} {v : K} {z} (hz : z ∈ Plate.band)
    (contact : ∀ τ, (R.plan w route waste).releases v z τ →
      Contact w R (v, z.1) (yaw z.2) τ)
    {N : Plate.Family K} (hN : N v = energy g)
    {c d : ℝ} (hc : 0 < c) (hd : 10 * c ≤ d) (hw : d ≤ w)
    (hx : Price (-c) X) (hl : Low c X)
    {s₀ s} (ha : a ≤ s₀) (hs : s₀ ≤ s) (hb : s ≤ b)
    (hl₁ : Low (w/4) (s - s₀)) (hl₂ : Low (w/4) (b - s))
    (at_z : (f a).1 = z.1) (heading : R.ray (v, z.1) = facing e (f a))
    {p} (rad : ExactPrice p (R.radius (v, z.1))) (hp : d + 5*c ≤ p)
    (trip : R.trip (v, z.1) = clock f s - clock f a)
    (D : ℝ) (tube : ∀ r ∈ Icc a b, ∀ x ∈ Plate.band,
      Price d (x.1 - (f r).1) → Price d (yaw x.2 - facing e (f r)) →
      Smooth g X (K.real D) x.1 ∧ x ∈ route v ∧ (s₀ ≤ r → x ∈ waste v))
    {t} (ht : 0 ≤ t) (hr : ∃ τ, t ≤ τ ∧ (R.plan w route waste).releases v z τ) :
    Nonempty (Flight w N (R.plan w route waste) v z t) := by
  obtain ⟨τ, lt, rel⟩ := hr
  have angle := (contact τ rel).angle rad
  rw [heading] at angle
  obtain ⟨k, hk, start, ey⟩ := h.match_momentum hz at_z angle
  have high u hu := (contact u hu).time.high
    (show c + w/4 < w/2 by linarith only [hc, hd, hw])
  rw [trip] at high
  refine h.certify hN hz hk hc hd hw hx hl (start.mono hp) D ?_ ht ?_
  · intro r hr hk' x hx
    have yaw_p := yaw_lip (Plate.mem_band.mp hk').low (mem_disc.mp hx).snd.price
    change Price (d - 0) (yaw x.2 - yaw (rescale k (f r)).2) at yaw_p
    rw [sub_zero, ey] at yaw_p
    have in_band := Plate.disc_subset_band hk' (by linarith only [hc, hd]) hx
    obtain ⟨m, gx, l⟩ := tube r hr x in_band (mem_disc.mp hx).fst.price yaw_p
    rw [plan_route, plan_waste]
    refine ⟨m, gx, fun hr' => l ?_⟩
    have hu := high _ hr'
    rw [sub_sub_sub_cancel_right] at hu
    apply (h.tempo.strictMono.le_iff_le ⟨ha, hs.trans hb⟩ hr).mp
    exact sub_le_sub_iff_left _ |>.mp (h.clock_diff hl ha hs hb hl₁ hu.sub_symm)
  · apply lt.trans
    have h' := h.clock_diff hl (ha.trans hs) hb le_rfl hl₂ (high τ rel)
    linarith only [h']

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
