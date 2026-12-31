module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMSafetyFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBeams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SitePorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith

/-!
# Obstacles to probes

Universal compactness/late-time argument for clearance (Md2, Xg3 and Ap).
If we have a suitable direction at a header and an obstacle satisfying
a condition at the sheet, any sufficiently close encounter with the
obstacle limits to an actual encounter (at finite time).

Also construct scouts (directions for well-separated probes) through
the red ray, and deliver the focus clearance contract `FocusClearAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Reef

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow
open _root_.Set _root_.Filter Cal Bichar Cyl Geometry Flight Ultra
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

section Landing

/-! ## General criterion -/

abbrev Hit (r : ℝ) (s : Shell) (x : V 4) (p : V 3) :=
  RayOn (met s.g) (Sector.stage r) x p

def repeatAt (s : Shell) (i : ℤ) (z : V 4) : V 4 :=
  dy (i * s.p) z

def entered (s : Shell) (x : V 4) (p : V 3) (t : ℝ) :=
  Sector.enter s.g t (x 0) (sp x, p)

/-- Seed setup: good flight, with an optional non-red label requirement. -/
structure Scout (r : ℝ) (s : Shell) (x : V 4) (p : V 3) (offRed : Prop) : Prop where
  early : x ∈ Sector.before 0.182
  exit : Sector.Exit s.g r (x 0) (sp x, p)
  entry : ∃ t : ℝ, qTime t ≤ x 0 ∧
    Through (met s.g) (Sector.stage r) (x 0) (sp x, p) (qTime t) ∧
    let e := entered s x p t
    rad e.1 < 0.114 ∧ s.sheet.Approaches s.i t e ∧
      (offRed → s.sheet.label s.i t e ≠ s.src t)

/-- How to handle an obstacle with limit on the sheet: distance to
actual red orbit controlled by distance of a sheet point to the obstacle.
This includes write endpoint contacts as well as the orbit itself.
If we don't have non-red past label, requires no such limit. -/
structure Rock (t : Hy Shell) (offRed : Prop) (z : V 4) (w : Hy (V 4)) : Prop where
  dom : z ∈ domI
  near : Near (𝓝 z) w
  sheet {u : Hy (V 4)} : Near (𝓝 (toI z)) u → Ev (t.sheet.gap u = 0) →
    offRed ∧ dist (sp u) (t.red (u 0)).1 ≲ dist u (toI w)

def toll (ν : ℝ) (x : V 4) (q : ℝ) := Real.exp (ν * age x q)

section
variable [SiteCore]

/-- A potential encounter by a ray near the scout. Rate ν pays the
exponential loss in the demanded clearance; may be zero if we're not
using label distinction. -/
structure Drift (φ : Farm) (r : ℝ) (s : Shell) (x₀ : V 4) (p₀ : V 3) (R : Prop)
    (t : Hy Shell) (x y : Hy (V 4)) (p : Hy (V 3)) (ν : ℝ) : Prop where
  head : Header φ r s
  scout : Scout r s x₀ p₀ R
  lim : StrongShell φ uf (@t) s
  start : Near (𝓝 x₀) x
  dir : Near (𝓝 p₀) p
  hit : Ev (Hit r t x p y)
  nonneg : 0 ≤ ν
  paid : R → ν = rate φ.θ.S

end

variable {φ : Farm} {r : ℝ} {s : Shell} {x₀ : V 4} {p₀ : V 3} {R : Prop}
  {t : Hy Shell} {x y : Hy (V 4)} {p : Hy (V 3)} {ν : ℝ}

lemma Scout.sails (h : Scout r s x₀ p₀ R) : Sails s r x₀ p₀ := by
  obtain ⟨a, ha, hd, hi, hl, -⟩ := h.entry
  exact ⟨h.exit, a, ha, hd, hi, hl⟩

lemma scout_sails (he : x₀ ∈ Sector.before 0.182) (h : Sails s r x₀ p₀) :
    Scout r s x₀ p₀ False := by
  obtain ⟨a, ha, hd, hi, hl⟩ := h.tail
  exact ⟨he, h.exit, a, ha, hd, hi, hl, False.elim⟩

lemma Scout.ne (h : Scout r s x₀ p₀ R) : p₀ ≠ 0 :=
  h.exit.spec.2.1.lives.start.2

/-! ## Helpers -/

lemma near_sp (h : Near (𝓝 x₀) x) : Near (𝓝 (sp x₀)) (sp x) :=
  h.map_nhds continuous_sp.continuousAt

lemma near_tx {a} {u : Hy ℝ} (hu : Near (𝓝 a) u) (hp : Near (𝓝 p₀) p) :
    Near (𝓝 (tx a p₀)) (tx u p) :=
  (hu.prodMk hp).map_nhds (continuous_fst.tx continuous_snd).continuousAt

lemma near_rad {n : ℕ} {a} {u : Hy (V n)} (hu : Near (𝓝 a) u) :
    Near (𝓝 (rad a)) (rad u) :=
  hu.map_nhds continuous_rad.continuousAt

lemma bounded {a} {u : Hy ℝ} (hu : Near (𝓝 a) u) : u ≲ 1 := by
  obtain ⟨C, -, h⟩ := hu.bounded
  exact bound_one_iff.mpr ⟨C, h.mono fun h => h.le⟩

lemma huge {u : Hy ℝ} (hu : Near atTop u) : 1 ≺ u := by
  intro h
  obtain ⟨C, h⟩ := bound_one_iff.mp h
  obtain ⟨i, hi, hi'⟩ := (h.and (near_atTop.mp hu (C+1))).exists
  exact (lt_add_one C).not_ge (hi'.trans ((le_abs_self _).trans hi))

lemma lip_lim {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {g : E → F}
    {a : E} {u v : Hy E}
    (hf : TendsCAt 1 uf (@f) g a) (hu : Near (𝓝 a) u) (hv : Near (𝓝 a) v) :
    dist (f u) (f v) ≲ dist u v := by
  have hc := (hf.fderiv_right (m := 0) (by simp)).tendsto.norm
  obtain ⟨T, hT, U, hU, h⟩ := mem_prod_iff.mp
    ((hf.eventually_contDiffAt le_rfl (by decide)).and
     (hc.eventually (Iic_mem_nhds (lt_add_one _))))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hU
  refine Bound.of_at (‖fderiv ℝ g a‖ + 1) ?_
  filter_upwards [hT, hu.mem (Metric.ball_mem_nhds _ hr), hv.mem (Metric.ball_mem_nhds _ hr)]
    with i hi hu hv
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
  exact (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (h (a := (i, w)) ⟨hi, hb hw⟩).1.differentiableAt_one)
    (fun w hw => (h (a := (i, w)) ⟨hi, hb hw⟩).2) hv hu

lemma lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    {a : E} {u v : Hy E}
    (hg : ContDiffAt ℝ 1 g a) (hu : Near (𝓝 a) u) (hv : Near (𝓝 a) v) :
    dist (g u) (g v) ≲ dist u v :=
  lip_lim hg.tendsCAt hu hv

lemma smaller {a b : Hy ℝ} (ha : Ev (0 ≤ a)) (hab : Ev (a ≤ b)) : a ≲ b :=
  Bound.of_le ha hab

lemma tri {E : Type} [PseudoMetricSpace E] {a b c : Hy E} {d : Hy ℝ}
    (h : dist a b ≲ d) (h' : dist b c ≲ d) : dist a c ≲ d :=
  (Bound.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle ..))).trans (h.add h')

lemma flip {E : Type} [PseudoMetricSpace E] {a b : Hy E} {d : Hy ℝ}
    (h : dist a b ≲ d) : dist b a ≲ d :=
  (Bound.of_ev_eq (.of_forall (dist_comm ..))).trans h

lemma one_le_toll (hp : 0 ≤ ν) (x₀) (q) : 1 ≤ toll ν x₀ q :=
  Real.one_le_exp_iff.mpr (mul_nonneg hp (Real.log_nonneg
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (rad_nonneg _)))))

/-! ## The tail in chamber coordinates -/

lemma through_disk [SiteCore] [DiskPastAPI] (hs : Header φ r s)
    {a b : ℝ} {e : Phase} (he : rad e.1 ≤ 0.114) (hp : e.2 ≠ 0) (hb : b ≤ a) :
    Through s.i (shell 0 0.114) a e b :=
  (hs.porch.setup_i ⟨by norm_num, by norm_num⟩).disk_past he hp hb

lemma disk_inside : shell 0 0.114 ⊆ inside :=
  fun _ hz => inside_117 (hz.2.trans (by norm_num))

lemma resize_entered {a : ℝ} :
    resize a (entered s x₀ p₀ a) = ray (met s.g) (x₀ 0) (sp x₀, p₀) (qTime a) := by
  simp [entered, Sector.enter, Sector.slice, qTime, Sector.inPhase, resize, smul_smul,
    ← Real.exp_add]

lemma entered_ne {a : ℝ}
    (ha : Lives (met s.g) (x₀ 0) (sp x₀, p₀) (qTime a)) :
    (entered s x₀ p₀ a).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos (-a)).ne' ha.finish.2

lemma Scout.past [SiteCore] [DiskPastAPI] [ChangeAPI] (h : Scout r s x₀ p₀ R)
    (hs : Header φ r s) {q : ℝ} (hq : q ≤ x₀ 0) :
    Through (met s.g) (Sector.stage r) (x₀ 0) (sp x₀, p₀) q := by
  obtain ⟨a, ha, ht, he, -⟩ := h.entry
  rcases le_total (qTime a) q with hqa | hqa
  · exact ht.sub (by rw [uIcc_of_ge ha]; exact ⟨hqa, hq⟩)
  let b := -Real.log (-q)
  have hqn : q < 0 := hqa.trans_lt (neg_neg_of_pos (Real.exp_pos _))
  have heq : qTime b = q := by simp only [neg_neg, qTime, b, Real.exp_log (neg_pos.mpr hqn)]
  have hb : b ≤ a := qTime_strictMono.le_iff_le.mp (by rwa [heq])
  have hd := through_disk hs he.le (entered_ne ht.lives) hb
  have hu := (through_resize hs.porch.live disk_inside).mpr hd
  rw [resize_entered, heq] at hu
  exact ht.trans (hs.porch_gate.past
    (hu.mono <| image_subset_iff.mpr fun _ _ => domI_subset_X (ofI_mem _)) hqa ht.finish)

lemma hit_inside [SiteCore] [DiskPastAPI] [ChangeAPI] (hs : Header φ r s)
    {a b : ℝ} (ha : Lives (met s.g) (x₀ 0) (sp x₀, p₀) (qTime a))
    (he : rad (entered s x₀ p₀ a).1 ≤ 0.114)
    {z} (hz : Hit r s x₀ p₀ z) (ht : z 0 = qTime b) (hb : b ≤ a) :
    z = ofI (tx b (ray s.i a (entered s x₀ p₀ a) b).1) := by
  have hd := through_disk hs he (entered_ne ha) hb
  have hr := ray_resize hs.porch.live disk_inside hd
  rw [resize_entered] at hr
  have hl := hz.through.lives
  have hz' := hz.pos
  rw [ht] at hl hz'
  rw [ha.comp hl] at hr
  rw [hr] at hz'
  rw [inside_place (disk_inside hd.finish), tx_zero, sp_tx, ← ht]
  exact ((congrArg (tx (z 0)) hz').trans (tx_sp z)).symm

namespace Drift
open Ultra.Extensions

variable [SiteCore] (h : Drift φ r s x₀ p₀ R t x y p ν)
include h

lemma headers [HeaderStrong] : Ev (Header φ r t) := h.head.strong' h.lim

lemma lite : Lite uf (fun _ => met t.g) (met s.g) X := by
  have ht : TendsCOn 2 uf (fun _ => t.g) s.g X :=
    fun z hz => (h.lim.tends z hz).of_le h.head.farm.porch_two
  exact (plus_of_tends (baseLimit_met h.head.base.good ht) (tendsCOn_met ht)).toLite

lemma phase : Near (𝓝 (sp x₀, p₀)) (sp x, p) := (near_sp h.start).prodMk h.dir

lemma finite_or_late [HeaderStrong] [DiskPastAPI] [ChangeAPI] [Sector.API] :
    (∃ z, Hit r s x₀ p₀ z ∧ Near (𝓝 z) y) ∨ Near atBot (y 0) := by
  suffices (∃ q, Through (met s.g) (Sector.stage r) (x₀ 0) (sp x₀, p₀) q ∧
      Near (𝓝 q) (y 0)) ∨ Near atBot (y 0) by
    refine this.imp_left ?_
    rintro ⟨q, hq, hn⟩
    refine ⟨_, RayOn.of_through hq, ?_⟩
    have he : Near (𝓝 (ray (met s.g) (x₀ 0) (sp x₀, p₀) q))
        (ray (met t.g) (x 0) (sp x, p) (y 0)) :=
      h.lite.tendsto_ray (hq.mono Sector.stage_subset) (h.start.apply 0) h.phase hn
    refine (near_tx hn he.fst).congr ?_
    filter_upwards [h.hit] with _ hk
    rw [hk.pos, tx_sp]
  by_cases he : Ev (x 0 ≤ y 0)
  · obtain ⟨-, -, H⟩ := Sector.transfer_exit (h.headers.mono fun ht => ht.porch_gate)
      h.head.porch_gate Sector.stage_subset h.lite (h.start.apply 0) h.phase h.scout.exit
    obtain ⟨q, -, hq, hn, -⟩ := H (y 0) (he.and (h.hit.mono fun hk => hk.through))
    exact .inl ⟨q, hq, hn⟩
  by_cases hlo : ∃ a : ℝ, Ev (a ≤ y 0)
  · obtain ⟨a, ha⟩ := hlo
    have hb : Ev (y 0 ≤ x 0) := (ev_not.mpr he).mono fun h => (not_le.mp h).le
    have hc := (h.start.apply 0).mem (Iic_mem_nhds (lt_add_one _))
    obtain ⟨q, -, hn⟩ := isCompact_Icc.exists_near (s := Icc a (x₀ 0 + 1))
      (ha.and ((hb.and hc).mono fun h => h.1.trans h.2))
    exact .inl ⟨q, h.scout.past h.head (hn.le (h.start.apply 0) hb), hn⟩
  exact .inr (tendsto_atBot.mpr fun a =>
    (ev_not.mpr (not_exists.mp hlo a)).mono fun h => (not_le.mp h).le)

end Drift

/-- The angular separation scale at a negative chamber time. -/
def spark (s : Shell) (b : ℝ) := Real.exp (0.001 * s.κ * b)

section
open scoped Ultra.UPar
open Real

lemma rate_floor [SiteCore] [HeaderFace] (hs : Header φ r s) :
    0.002 * s.κ ≤ rate φ.θ.S := by
  have hk := (abs_lt.mp hs.front.planned).1
  have h : (1:ℝ) ≤ φ.θ.S := by upar at hs.farm.turf.tower
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le h
    (show (-1:ℝ) ≤ -(1/100) by norm_num))
  rw [rpow_neg_one, ← inv_le_inv₀ (by positivity) (mul_pos (by norm_num) hs.κ_pos),
    inv_inv, mul_inv_rev]
  upar at hs.farm.turf.tower [hk]

lemma spark_tiny {b : Hy ℝ} (hk : 0 < s.κ) (hb : Near atBot b) :
    spark s b ≺ 1 :=
  near_zero_iff.mp (tendsto_exp_atBot.comp
    (hb.tendsto.const_mul_atBot (mul_pos (by norm_num : (0:ℝ)<0.001) hk)))

lemma age_min (z : V 4) (hz : 0 < rad z) (b : ℝ) :
    -b - log (rad z) ≤ age z (qTime b) := by
  have he : exp (-b) ≤ rad z + |qTime b - z 0| := by
    have : |z 0| ≤ rad z := (norm_le_pi_norm z 0).trans (norm_le_rad z)
    unfold qTime
    linarith only [(abs_le.mp this).1, neg_le_abs (-exp (-b) - z 0)]
  have hl := log_le_log (div_pos (exp_pos _) hz) (div_le_div_of_nonneg_right he hz.le)
  rwa [log_div (exp_pos _).ne' hz.ne', log_exp, add_div, div_self hz.ne'] at hl

lemma Drift.spark_covers [SiteCore] [HeaderFace] (h : Drift φ r s x₀ p₀ R t x y p ν)
    {b : Hy ℝ} (hb : Near atBot b) (ht : Ev (y 0 = qTime b)) (hr : R) :
    Ev (1 ≤ toll ν x (y 0) * spark s b) := by
  have hx := rad_pos_iff.mpr h.scout.early.1
  obtain ⟨C, hc, he⟩ := (near_rad h.start).bounded
  have hr' := (rate_floor h.head).trans (h.paid hr).ge
  filter_upwards [he, ht, (near_rad h.start).ev_pos hx, hb.mem (Iic_mem_atBot 0),
    hb.mem (Iic_mem_atBot (-2 * log C))] with _ he ht hx hb hc
  change b ≤ _ at hb hc
  have hl := log_le_log hx ((le_abs_self _).trans he.le)
  have ha : -b/2 ≤ age x (qTime b) := by linarith only [age_min x hx b, hl, hc]
  rw [ht, toll, spark, ← exp_add, one_le_exp_iff]
  have hm := mul_le_mul hr' ha (by linarith only [hb]) h.nonneg
  linarith only [hm]

end

lemma gap_eq (h : Sheet) (z) :
    h.gap z = rad (sp z) - h.r (z 0) (angle (sp z)) := rfl

section

variable [SiteCore] [HeaderFace] (hs : Header φ r s)
include hs

lemma gap_shift (a) (v : V 3) (i : ℤ) :
    s.sheet.gap (tx (a + i * s.P) v) = s.sheet.gap (tx a v) := by
  simp only [gap_eq, sp_tx, tx_zero]
  have h : Function.Periodic (fun b => s.sheet.r b (angle v)) s.P :=
    fun b => congrArg (fun sh : Sheet => sh.r b (angle v)) hs.setting.periodic.sheet
  exact congrArg (rad v - ·) (h.int_mul i a)

lemma red_periodic : Function.Periodic s.red s.P := by
  intro a
  rw [Shell.red, Shell.red, hs.periodic_src]
  exact congrArg (fun sh : Sheet => sh.phase a (s.src a)) hs.setting.periodic.sheet

lemma red_gap (a) : s.sheet.gap (tx a (s.red a).1) = 0 :=
  hs.setting.valid.gap_pt a (s.src a)

lemma band_gap {z} (hz : s.sheet.gap z = 0) :
    rad (sp z) ∈ Ioo 0.0995 0.104 := by
  rw [gap_eq, sub_eq_zero] at hz
  rw [hz]
  exact hs.front.band ..

lemma band_red (a) : rad (s.red a).1 ∈ Ioo 0.0995 0.104 := by
  simpa only [sp_tx] using band_gap hs (red_gap hs a)

lemma red_ray (a b) : (ray s.i a (s.red a) b).1 = (s.red b).1 := by
  rw [← pRay_fst, hs.pRay_red]

lemma red_label [Sheet.LabelAPI] (a) :
    s.sheet.label s.i a (s.red a) = s.src a := by
  rw [Shell.red, hs.setting.valid.label_phase, angle_eq (hs.ns.sourcePole.orbit.rad _)]

end

lemma ray_here [SiteCore] [DiskPastAPI] (hs : Header φ r s)
    {a} {e : Phase} (ha : s.sheet.Approaches s.i a e) (hd : rad e.1 ≤ 0.114)
    (hp : e.2 ≠ 0) :
    s.sheet.RayHere s.i {z | rad (sp z) < 0.14} a e :=
  ⟨ha, fun _ hb => (through_disk hs hd hp hb).finish.2.trans_lt (by norm_num)⟩

lemma red_here [SiteCore] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] (hs : Header φ r s)
    (a) : s.sheet.RayHere s.i {z | rad (sp z) < 0.14} a (s.red a) :=
  ray_here hs (hs.setting.valid.approaches_phase a (s.src a))
    ((band_red hs a).2.le.trans (by norm_num)) (hs.lives_red a a).start.2

namespace Drift

variable [SiteCore] (h : Drift φ r s x₀ p₀ R t x y p ν)
include h

lemma entry [DiskPastAPI] [HeaderStrong] [ChangeAPI]
    {b : Hy ℝ} (hb : Near atBot b) (ht : Ev (y 0 = qTime b)) :
    ∃ a e₀, s.sheet.RayHere s.i {z | rad (sp z) < 0.14} a e₀ ∧
      (R → s.sheet.label s.i a e₀ ≠ s.src a) ∧
      ∃ e : Hy Phase, Near (𝓝 e₀) e ∧ Ev (y = ofI (tx b (ray t.i a e b).1)) := by
  obtain ⟨a, -, ha, hr, he, hs⟩ := h.scout.entry
  refine ⟨_, _, ray_here h.head he hr.le (entered_ne ha.lives), hs,
    entered t x p a, ?_⟩
  have hd := ha.mono Sector.stage_subset
  have hn : Near (𝓝 (entered s x₀ p₀ a)) (entered t x p a) := by
    have hq : Near (𝓝 (ray (met s.g) (x₀ 0) (sp x₀, p₀) (qTime a)))
        (ray (met t.g) (x 0) (sp x, p) (qTime a)) :=
      h.lite.tendsto_ray hd (h.start.apply 0) h.phase tendsto_const_nhds
    exact ((Near.const _).smul hq.fst).prodMk ((Near.const _).smul hq.snd)
  refine ⟨hn, ?_⟩
  have hl : Ev (Lives (met t.g) (x 0) (sp x, p) (qTime a)) :=
    ((h.start.apply 0).prodMk (h.phase.prodMk (Near.const (qTime a)))).index_pair.ev
      (h.lite.at_segment hd).lives
  filter_upwards [h.headers, hl, (near_rad hn.fst).mem (Iic_mem_nhds hr), h.hit, ht,
    hb.mem (Iic_mem_atBot a)] with _ hH hl hr hy ht hb
  exact hit_inside hH hl hr hy ht hb

variable [HeaderStrong] [HeaderFace] [EnvelopeAPI] [Sheet.GentleHighAPI]

lemma tracks {a} {e₀} (he₀ : s.sheet.RayHere s.i {z | rad (sp z) < 0.14} a e₀)
    {e : Hy Phase} (he : Near (𝓝 e₀) e)
    {b : Hy ℝ} (hb : Near atBot b) :
    ∃ w : Hy (V 3), Ev (t.sheet.gap (tx b w) = 0) ∧
      dist (ray t.i a e b).1 w ≲ spark s b := by
  let u : Hy Phase := t.sheet.phase b (t.sheet.labelAt t.i a e b)
  refine ⟨u.1, h.headers.mono (fun ht => ht.setting.valid.gap_pt ..), ?_⟩
  have hk : Near (𝓝 (0 : Phase))
      (Real.exp (0.7*s.κ*(-b)) • (pRay t.i a e b - u)) :=
    by
      have hn := ((h.head.strong_high h.lim).track he₀ hb).near ((Near.const a).prodMk he)
      dsimp only [Pi.zero_apply] at hn
      exact hn
  have hf : Near (𝓝 (0 : V 3))
      (Real.exp (0.7*s.κ*(-b)) • ((ray t.i a e b).1 - u.1)) := by
    simpa only [Prod.fst_zero, Prod.smul_fst, Prod.fst_sub, pRay_fst] using hk.fst
  refine Bound.of_le (.of_forall dist_nonneg) ?_
  filter_upwards [hb.mem (Iic_mem_atBot 0), hf.norm.mem (Iic_mem_nhds
    (by simp : ‖(0 : V 3)‖ < 1))] with _ hb hf
  rw [mem_Iic, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hf
  rw [dist_eq_norm, ← mul_le_mul_iff_right₀ (Real.exp_pos (0.7*s.κ*(-b)))]
  refine hf.trans ?_
  rw [spark, ← Real.exp_add, Real.one_le_exp_iff]
  linarith only [mul_nonpos_of_nonneg_of_nonpos h.head.κ_pos.le (show b ≤ 0 from hb)]

variable [Sheet.LabelAPI] [DiskPastAPI]

lemma separates {a} {e₀} (he₀ : s.sheet.RayHere s.i {z | rad (sp z) < 0.14} a e₀)
    (hne : s.sheet.label s.i a e₀ ≠ s.src a)
    {e : Hy Phase} (he : Near (𝓝 e₀) e)
    {b : Hy ℝ} (hb : Near atBot b) :
    spark s b ≺ dist (angle (ray t.i a e b).1) (angle (t.red b).1) := by
  have hf := ((h.head.faceConvergence' h.lim).red a trivial).near (Near.const a)
  have hs := (h.head.strong_high h.lim).separates he₀ (red_here h.head a)
    (by rwa [red_label h.head]) (Near.const a) he hf hb
  have hs' : 1 ≺ (spark s b)⁻¹ * dist (angle (ray t.i a e b).1) (angle (t.red b).1) := by
    refine huge (hs.congr ?_)
    filter_upwards [h.headers] with _ ht
    rw [red_ray ht, spark, mul_neg, Real.exp_neg]
  have hp : Ev (0 < spark s b) := .of_forall (Real.exp_pos _)
  ugrow [hs', hp]

lemma late [ChangeAPI] (hl : Near atBot (y 0)) :
    ∃ (b : Hy ℝ) (v w : Hy (V 3)), Ev (y = ofI (tx b v)) ∧ Ev (t.sheet.gap (tx b w) = 0) ∧
      dist v w ≲ spark s b ∧ spark s b ≺ 1 ∧
      (R → Ev (1 ≤ toll ν x (y 0) * spark s b) ∧
        spark s b ≺ dist (angle v) (angle (t.red b).1)) := by
  let b : Hy ℝ := -Real.log (-y 0)
  have hb : Near atBot b :=
    ((hl.map tendsto_neg_atBot_atTop).map Real.tendsto_log_atTop).map tendsto_neg_atTop_atBot
  have ht : Ev (y 0 = qTime b) := by
    filter_upwards [hl.mem (Iio_mem_atBot 0)] with _ hy
    simp only [b, qTime, neg_neg, Real.exp_log (neg_pos.mpr (show y 0 < 0 from hy))]
  obtain ⟨a, e₀, he₀, hne, e, he, hy⟩ := h.entry hb ht
  obtain ⟨w, hw, hd⟩ := h.tracks he₀ he hb
  exact ⟨b, _, w, hy, hw, hd, spark_tiny h.head.κ_pos hb,
    fun hr => ⟨h.spark_covers hb ht hr, h.separates he₀ (hne hr) he hb⟩⟩

end Drift

/-! ## Moving between echoes -/

lemma again (s : Shell) (i j : ℤ) (z) :
    repeatAt s i (repeatAt s j z) = repeatAt s (i+j) z := by
  rw [repeatAt, repeatAt, repeatAt, add_mul, dy_add]

lemma again_zero (s : Shell) (z) : repeatAt s 0 z = z := by simp [repeatAt]

lemma again_I (s : Shell) (i : ℤ) (a v) :
    repeatAt s i (ofI (tx a v)) = ofI (tx (a - i * s.P) v) := by
  rw [ofI_shift, Shell.P, ← shift_mul, exp_shift]; rfl

lemma again_E (s : Shell) (i : ℤ) (a v) :
    repeatAt s i (ofE (tx a v)) = ofE (tx (a + i * s.P) v) := by
  rw [ofE_shift, Shell.P, ← shift_mul, exp_shift]; rfl

lemma finite_choice {E : Type} {U : Set E} (hf : U.Finite)
    {u : Hy E} (hu : Ev (u ∈ U)) : ∃ a ∈ U, Ev (u = a) := by
  by_contra! h
  obtain ⟨i, hi, hj⟩ := (hu.and
    ((eventually_all_finite hf).mpr (fun a ha => (ev_not.mpr (h a ha))))).exists
  exact hj _ hi rfl

lemma finite_int {j : Hy ℤ} {a : ℝ} (h : Near (𝓝 a) (Int.cast j)) : ∃ i, Ev (j = i) := by
  obtain ⟨C, -, hc⟩ := h.bounded
  obtain ⟨b, hb⟩ := exists_int_gt C
  have hj : Ev (j ∈ Icc (-b) b) := by
    filter_upwards [hc] with _ hc
    rw [mem_Icc, ← abs_le]
    exact_mod_cast (show |(j : ℝ)| ≤ b from (hc.trans hb).le)
  obtain ⟨i, -, hi⟩ := finite_choice (finite_Icc ..) hj
  exact ⟨i, hi⟩

lemma echo_return (hp : 0 < s.P) {z w : V 4} (hz : z ≠ 0) (hw : w ≠ 0)
    {j : Hy ℤ} (hy : Near (𝓝 z) y) (hn : Near (𝓝 w) (repeatAt s j y)) :
    ∃ i, Ev (j = i) ∧ repeatAt s i z = w := by
  have hz' := hy.map_nhds (contDiffAt_ell (m := 1) hz).continuousAt
  have hw' := hn.map_nhds (contDiffAt_ell (m := 1) hw).continuousAt
  have hc : Near (𝓝 ((ell w - ell z) / s.P)) (Int.cast j) := by
    refine ((hw'.sub hz').div (Near.const _) hp.ne').congr ?_
    filter_upwards [hy.ev_ne (Near.const _) hz] with _ hy
    rw [repeatAt, ell_dy hy, add_sub_cancel_left, shift_mul]
    exact mul_div_cancel_right₀ _ hp.ne'
  obtain ⟨i, hi⟩ := finite_int hc
  refine ⟨i, hi, ?_⟩
  exact (hy.map_nhds (contDiff_dy (m := 1) _).continuous.continuousAt).eq_of_eq hn
    (filter_all _ => by rw [¡hi]; rfl)

lemma angle_close {u v : Hy (V 3)} {d : Hy ℝ} (hs : d ≺ 1)
    (hu : Near (𝓝 p₀) u) (hv : Ev (0.0995 ≤ rad v)) (h : dist u v ≲ d) :
    dist (angle u) (angle v) ≲ d := by
  have hn := hu.trans_dist (near_zero_iff.mpr (h.trans_strict hs))
  have he := (Near.const _).le (near_rad hn) hv
  have hp := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) he)
  exact (lip (contDiffAt_angle hp) hu hn).trans h

variable {z : V 4} {w : Hy (V 4)} {j : Hy ℤ}

namespace Drift

variable [SiteCore] (h : Drift φ r s x₀ p₀ R t x y p ν)
include h

variable [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI]

/-- No late close encounter in a rock's frame. -/
lemma no_late (hw : Rock t R z w) (hy : Near (𝓝 z) (repeatAt s (-j) y))
    (hc : toll ν x (y 0) * dist (repeatAt s (-j) y) w ≺ 1)
    (hl : Near atBot (y 0)) : False := by
  obtain ⟨b, v, u, he, hg, hd, hs, hsep⟩ := h.late hl
  let a : Hy ℝ := b + j * t.P
  have hae : Ev (toI (repeatAt s (-j) y) = tx a v) := by
    filter_upwards [he, h.lim.same_P] with _ he hp
    rw [he, again_I, toI_ofI, Int.cast_neg, neg_mul, sub_neg_eq_add, ← hp]
  have hv := (hy.map_nhds (contDiffAt_toI hw.dom).continuousAt).congr hae
  have ht : dist (tx a v) (tx a u) ≲ spark s b := by
    simpa only [dist_tx, dist_self, max_eq_right dist_nonneg] using hd
  have hu := hv.trans_dist (near_zero_iff.mpr (ht.trans_strict hs))
  have hgu : Ev (t.sheet.gap (tx a u) = 0) := by
    filter_upwards [h.headers, hg] with _ hh hg
    exact (gap_shift hh b u j).trans hg
  obtain ⟨hr, hr'⟩ := hw.sheet hu hgu
  obtain ⟨hp, hsep⟩ := hsep hr
  have hc' : dist (repeatAt s (-j) y) w ≲ spark s b := by ugrow [hc, hp]
  have hwu : dist (tx a v) (toI w) ≲ spark s b := by
    have hi := lip ((contDiffAt_toI hw.dom).of_le (by decide)) hy hw.near
    exact (hi.trans hc').congr (filter_all _ => by rw [¡hae]) (.of_forall rfl)
  have hur : dist u (t.red b).1 ≲ spark s b := by
    refine (hr'.trans (tri (flip ht) hwu)).congr ?_ (.of_forall rfl)
    filter_upwards [h.headers] with _ hh
    rw [sp_tx, tx_zero]
    simp only [a, (red_periodic hh).int_mul j b]
  exact hsep (angle_close hs (by simpa only [sp_tx] using near_sp hv)
    (h.headers.mono fun hh => (band_red hh b).1.le) (tri hd hur))

end Drift

lemma dist_switch {f : Hy ℝ} (hf : Ev (1 ≤ f)) (h : f * dist y w ≺ rad y) :
    f * dist y w ≺ rad w := by
  have hd : rad y - rad w ≲ f * dist y w := by
    refine Bound.of_at (Real.sqrt (↑(4:ℕ))) ?_
    filter_upwards [hf] with _ hf
    apply (abs_rad_sub_rad_le ..).trans
    apply (rad_le _).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left dist_nonneg hf).trans (le_abs_self _)) (Real.sqrt_nonneg _)
  refine h.trans_bound ?_
  by_contra hw
  have hw' : rad w ≺ rad y := hw
  have he := (hd.trans_strict h).add hw'
  exact he (Bound.of_ev_eq (.of_forall (sub_add_cancel ..).symm))

lemma dist_frame {f : Hy ℝ} (hf : Ev (1 ≤ f)) (hw : Near (𝓝 z) w)
    (h : f * dist y (repeatAt s j w) ≺ rad (repeatAt s j w)) :
    Near (𝓝 z) (repeatAt s (-j) y) ∧ f * dist (repeatAt s (-j) y) w ≺ 1 := by
  let k : Hy ℝ := 2 ^ (j * s.p : ℤ)
  have he : Ev (dist y (repeatAt s j w) = k * dist (repeatAt s (-j) y) w) := by
    filter_upwards with i
    have hd := dist_smul₀ k (repeatAt s (-j) y) w
    rw [Real.norm_of_nonneg (by dsimp [k]; positivity : 0 ≤ k)] at hd
    change dist (repeatAt s j (repeatAt s (-j) y)) (repeatAt s j w) = _ at hd
    rwa [again, add_neg_cancel, again_zero] at hd
  have hr : Ev (rad (repeatAt s j w) = k * rad w) := .of_forall (rad_dy ..)
  have hh := bounded (near_rad hw)
  constructor
  · apply hw.trans_dist (near_zero_iff.mpr ?_)
    apply (Bound.of_ev_eq (.of_forall (dist_comm ..))).trans_strict
    ugrow [h, he, hr, hh, hf]
  · ugrow [h, he, hr, hh]

section
variable [SiteCore] [HeaderStrong] [HeaderFace] [Sheet.LabelAPI] [DiskPastAPI] [ChangeAPI]
  [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]

/-- Clearance criterion. If separation fails then the relative echo
is standard and there is a genuine meeting in the limit. -/
lemma Drift.impact (h : Drift φ r s x₀ p₀ R t x y p ν) (hw : Rock t R z w)
    (hc : toll ν x (y 0) * dist y (repeatAt s j w) ≺ rad (repeatAt s j w)) :
    ∃ i, Ev (j = i) ∧ Hit r s x₀ p₀ (repeatAt s i z) ∧ Near (𝓝 (repeatAt s i z)) y := by
  obtain ⟨hn, hd⟩ := dist_frame (.of_forall (one_le_toll h.nonneg ..)) hw.near hc
  obtain ⟨u, hu, hy⟩ := h.finite_or_late.resolve_right (h.no_late hw hn hd)
  have hn' : Near (𝓝 u) (repeatAt s j (repeatAt s (-j) y)) := by
    simpa only [again, add_neg_cancel, again_zero]
  obtain ⟨i, hi, he⟩ := echo_return h.head.P_pos (domI_subset_X hw.dom) hu.mem.1 hn hn'
  exact ⟨i, hi, he.symm ▸ And.intro hu hy⟩

end

/-! ## Helpers for applications -/

lemma near_I (hx : Near (𝓝 x₀) x) : Near (𝓝 (ofI x₀)) (ofI x) :=
  hx.map_nhds contDiff_ofI.continuous.continuousAt

lemma dom_rock (hz : Near (𝓝 z) w) (hd : z ∈ domI)
    (hf : ∀ (u : Hy (V 4)), Near (𝓝 (toI z)) u → ¬ Ev (t.sheet.gap u = 0)) :
    Rock t R z w :=
  ⟨hd, hz, fun hu hg => (hf _ hu hg).elim⟩

lemma band_rock [SiteCore] [HeaderFace] (hh : Ev (Header φ r t))
    (hz : Near (𝓝 z) w) (hd : z ∈ domI) (hw : rad (sp (toI z)) ∉ Icc 0.0995 0.104) :
    Rock t R z w := by
  refine dom_rock hz hd fun u hu hg => hw ((near_rad (near_sp hu)).closed isClosed_Icc ?_)
  filter_upwards [hh, hg] with _ ht hg
  exact Ioo_subset_Icc_self (band_gap ht hg)

/-- Red event, chamber coordinates. -/
def redAt (s : Shell) (a : ℝ) := tx a (s.red a).1

def beacon (s : Shell) (a : ℝ) := ofI (redAt s a)

lemma beacon_shift [SiteCore] [HeaderFace] (hs : Header φ r s) (a : ℝ) (i : ℤ) :
    repeatAt s i (beacon s a) = beacon s (a-i*s.P) := by
  simp only [beacon, redAt, again_I, ((red_periodic hs).int_mul i).sub_eq]

section
variable [SiteCore] [HeaderStrong] (hs : Header φ r s) (ht : StrongShell φ uf (@t) s)
  {a : ℝ} {b : Hy ℝ}
include hs ht

lemma red_near (hb : Near (𝓝 a) b) :
    Near (𝓝 (redAt s a)) (redAt t b) :=
  near_tx hb (((hs.faceConvergence' ht).red a trivial).near hb).fst

lemma red_dist (hb : Near (𝓝 a) b) (hy : Near (𝓝 (redAt s a)) y) :
    dist (sp y) (t.red (y 0)).1 ≲ dist y (redAt t b) := by
  apply tri (b := (t.red b).1)
  · exact Bound.of_le (.of_forall dist_nonneg) (.of_forall (by
      intro i
      simpa only [redAt, sp_tx] using dist_sp_le y (redAt t b)))
  · apply flip
    have hr := ((hs.faceConvergence' ht).red a trivial).of_le
      (le_trans (by decide : (1:ℕ∞ω) ≤ 5) hs.farm.porch_five)
    have hn : Near (𝓝 a) (y 0) := by simpa only [redAt, tx_zero] using hy.apply 0
    calc
      _ ≲ dist (t.red (y 0)) (t.red b) :=
        Bound.of_le (.of_forall dist_nonneg)
          (.of_forall (by intro i; rw [Prod.dist_eq]; exact le_max_left ..))
      _ ≲ dist (y 0) b := lip_lim hr hn hb
      _ ≲ _ := Bound.of_le (.of_forall dist_nonneg) (.of_forall (by
        intro i
        simpa only [redAt, tx_zero] using dist_le_pi_dist y (redAt t b) 0))

lemma red_rock (hb : Near (𝓝 a) b) :
    Rock t True (beacon s a) (beacon t b) where
  dom := ofI_mem _
  near := near_I (red_near hs ht hb)
  sheet hy _ := by
    rw [beacon, toI_ofI] at hy
    exact ⟨trivial, by simpa only [beacon, toI_ofI] using red_dist hs ht hb hy⟩

end

lemma same_dir [SiteCore] [BeamAPI] (hp : p₀ ≠ 0) (hd : Near (𝓝 (dir p₀)) (dir p))
    (hy : Ev (Hit r t x p y)) :
    ∃ q : Hy (V 3), Near (𝓝 p₀) q ∧ Ev (Hit r t x q y) := by
  refine ⟨rad p₀ • dir p, ?_, ?_⟩
  · simpa only [rad_smul_dir] using (Near.const (rad p₀)).smul hd
  · filter_upwards [hy] with _ hy
    apply rayOn_dir.mp
    rw [dir_smul (rad_pos_iff.mpr hp), dir_dir]
    exact rayOn_dir.mpr hy

lemma cap_ok [SiteCore] (hs : Header φ r s) : cut r ∈ Icc (cut 0.182) (cut 0.203) :=
  ⟨cut_strictMonoOn.monotoneOn (by norm_num) hs.porch_gate.pos hs.porch_range.1,
    cut_strictMonoOn.monotoneOn hs.porch_gate.pos (by norm_num) hs.porch_range.2⟩

lemma good [SiteCore] [EnvelopeAPI] (hs : Header φ r s) (hc : Scout r s x₀ p₀ R)
    (ht : StrongShell φ uf (@t) s)
    (hx : Near (𝓝 x₀) x) (hp : Near (𝓝 (dir p₀)) (dir p)) (hn : Ev (rad p * rad x = 1))
    {B : Hy ℝ} (hb : Near atTop B) :
    Ev (∀ c ∈ Icc (cut 0.182) (cut 0.203), ∀ b ≥ B, ∀ h,
      Flight.Good c b (rate φ.θ.S) (met t.g) h x p) := by
  obtain ⟨b, -, U, hU, hg⟩ := hs.strong_flights ht hc.sails
  filter_upwards [hg, (hx.prodMk hp).mem hU, hx.open Sector.isOpen_before hc.early,
    near_atTop.mp hb b, hn] with _ hg hm hx hb hn c hc b' hb'
  exact (hg _ _ hm hn).good hc ((le_of_lt hx.2).trans hc.1) (hb.trans hb')

lemma rate_nn (S : ℕ) : 0 ≤ rate S := by unfold rate; positivity

lemma pay {a d B : Hy ℝ} {q : Hy ℝ} (hb : Near atTop B) (hd : Ev (0 ≤ d))
    (ha : a ≲ toll ν x q * d) :
    Ev (a ≤ cost B ν x q * d) := by
  obtain ⟨C, -, h⟩ := ha
  filter_upwards [h, near_atTop.mp hb C, hd] with _ h hb hd
  have hn := mul_nonneg (show 0 ≤ toll ν x q from (Real.exp_pos _).le) hd
  rw [abs_of_nonneg hn] at h
  rw [cost, mul_assoc]
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right hb hn))

end Landing

/-! ## Avoiding thin sets -/

lemma thin_line (U : Set ℝ) : HNull 2 U :=
  null_line.mp (Mfd.Null.of_lt (by decide))

lemma avoid_thin {U : Set (V 3)} (hu : HNull 3 U) (p : V 3) :
    ∃ᶠ v in 𝓝 p, v ∉ U := by
  have hd : Dense Uᶜ := (null_flat.mpr hu).dense_compl
  exact mem_closure_iff_frequently.mp (hd p)

lemma thin_single_dir {U : Set (V 3)}
    (hu : ∀ p ∈ U, ∀ q ∈ U, dir p = dir q) : HNull 3 U := by
  rcases U.eq_empty_or_nonempty with he|⟨p, hp⟩
  · rw [he]; exact .empty
  apply ((thin_line univ).image (f := fun a => a • dir p)
      (differentiable_id.smul_const _).differentiableOn |>.mono_dim (by decide : 2 ≤ 3)).mono
  exact fun q hq => ⟨rad q, trivial, by rw [hu p hp q hq]; exact rad_smul_dir _⟩

/-! ## Scouts starting in the inner disk -/

variable {φ : Farm} {r : ℝ} {s : Shell} {z : V 4} {a b : ℝ} {e : Phase} {p : V 3}

lemma disk_before {c : ℝ} (hc : 0.182 ≤ c) (hz : rad (sp z) ≤ 0.114) :
    ofI z ∈ Sector.before c :=
  Sector.tube_before (rho := 0.114) (le_trans (by norm_num) hc)
    (lt_of_lt_of_le (by norm_num) hc) ⟨ofI_mem z, by simpa only [mem_ofPred, toI_ofI]⟩

lemma inner_scout [Sheet.LabelAPI] (hd : rad (sp z) < 0.114)
    (he : Sector.Exit s.g r (ofI z 0) (sp (ofI z), p))
    (ha : s.sheet.Approaches s.i (z 0) (sp z, p))
    (hne : s.sheet.label s.i (z 0) (sp z, p) ≠ s.src (z 0)) :
    Scout r s (ofI z) p True := by
  have h := inside_place (inside_117 (hd.le.trans (by norm_num)))
  have ht : ofI z 0 = qTime (z 0) := by rw [h, tx_zero]
  refine ⟨disk_before le_rfl hd.le, he, z 0, ht.ge,
    he.spec.2.1.sub (by rw [ht]; exact left_mem_uIcc), ?_⟩
  have hc : entered s (ofI z) p (z 0) = rescale (Real.exp (-(z 0))) (sp z, p) := by
    unfold entered Sector.enter
    rw [show Sector.slice (z 0) = ofI z 0 from ht.symm, ray_self]
    rw [Sector.inPhase]
    simp only [sp_ofI, rescale, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  rw [hc]
  dsimp only
  rw [Sheet.label_rescale _ _ _ _ (Real.exp_pos _)]
  exact ⟨hd, ha.approaches_rescale (Real.exp_pos _), fun _ => hne⟩

lemma beam_scout [SiteCore] [BeamAPI] [Sheet.LabelAPI]
    (hs : Header φ r s) (hb : Cal.Beam φ s z p) :
    Scout r s (ofI z) p True :=
  let vi := hs.beams.visionI hb.sight
  inner_scout (hb.sight.tube.trans_lt (hs.farm.rho_lt.trans (by norm_num)))
    (hs.beams.visionX hb.sight).exit vi.approaches (vi.nonpolar hb.incoming).1

/-! ## Directions through red -/

/-- A ray from a sight vertex meeting red with given momentum. -/
structure Backlight (φ : Farm) (s : Shell) (b : ℝ) (p : V 3) (a : ℝ) (e : Phase) :
    Prop where
  lt : a < b
  sight : Sight φ s (tx a e.1) e.2
  disk : Through s.i (shell 0 0.114) a e b
  red : ray s.i a e b = ((s.red b).1, p)

def Lit (φ : Farm) (s : Shell) (b : ℝ) (p : V 3) :=
  ∃ a e, Backlight φ s b p a e

namespace Backlight

variable (h : Backlight φ s b p a e)
include h

lemma through : Through s.i (shell 0 Sector.R) a e b :=
  h.disk.mono (fun _ hz => ⟨hz.1, hz.2.trans (by norm_num [Sector.R])⟩)

lemma reach_red : ReachI s (tx a e.1) e.2 (redAt s b) := by
  constructor
  · simpa only [tx_zero, sp_tx, Prod.mk.eta, redAt] using h.through
  · simp only [tx_zero, sp_tx, Prod.mk.eta, redAt, h.red]

lemma ne : p ≠ 0 := by
  simpa only [h.red] using h.disk.lives.finish.2

lemma approaches [SiteCore] [BeamAPI] [Sheet.LabelAPI] (hs : Header φ r s) :
    s.sheet.Approaches s.i b ((s.red b).1, p) := by
  have ha := (hs.beams.visionI h.sight).approaches
  rw [tx_zero, sp_tx, Prod.mk.eta] at ha
  simpa only [h.red] using ha.approaches_ray h.disk.lives

lemma scout [SiteCore] [HeaderFace] [BeamAPI] [Sheet.LabelAPI] [EnvelopeAPI]
    (hs : Header φ r s) (hne : s.sheet.label s.i b ((s.red b).1, p) ≠ s.src b) :
    Scout r s (beacon s b) p True := by
  have hd : rad (s.red b).1 < 0.114 := (band_red hs b).2.trans (by norm_num)
  have hx := hs.sails_crossing (t := b) h.sight
  simp only [tx_zero, sp_tx, Prod.mk.eta, h.red] at hx
  apply inner_scout _ (hx h.through hd).exit
  · simpa only [sp_tx, tx_zero] using h.approaches hs
  · simpa only [sp_tx, tx_zero]
  · simpa only [sp_tx]

section
variable [SiteCore] [HeaderFace] [BeamAPI] [Sheet.LabelAPI] (hs : Header φ r s)
include hs

lemma rank : s.sheet.SkyRank s.i b ((s.red b).1, p) := by
  have hr := (hs.beams.visionI h.sight).hit_rank h.reach_red (red_gap hs b)
  simp only [redAt, tx_zero, sp_tx, Prod.mk.eta, pRay, h.red] at hr
  exact ((hs.setting.labeling hs.gentle).rank_rescale (h.approaches hs)
    (inv_pos.mpr (rad_pos_iff.mpr h.ne))).mp hr

lemma diff : DifferentiableAt ℝ (s.sheet.label s.i b) ((s.red b).1, p) :=
  ((hs.setting.labeling hs.gentle).label_cd (h.approaches hs)).differentiableAt_one.comp _
    (differentiableAt_const _ |>.prodMk differentiableAt_id)

lemma varies : ∃ᶠ q in 𝓝 p, s.sheet.label s.i b ((s.red b).1, q) ≠ s.src b := by
  by_contra hf
  have he : (fun q => s.sheet.label s.i b ((s.red b).1, q)) =ᶠ[𝓝 p] fun _ => s.src b :=
    (not_frequently.mp hf).mono fun _ => not_not.mp
  have hd := (h.diff hs).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  have hz := (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const ..)
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := dotProductBilin ℝ ℝ p) (by simp))
  exact hv' (h.rank hs v (LinearMap.mem_ker.mp hv) (DFunLike.congr_fun hz v))

end

lemma reach_X [SiteCore] [BeamAPI] [ChangeAPI] (hs : Header φ r s)
    (hz : Hit r s (beacon s b) p z) :
    ReachX r s (tx a e.1) e.2 z := by
  have lim : ofI '' shell 0 0.114 ⊆ Sector.stage r := by
    rintro _ ⟨_, hx, rfl⟩
    exact Sector.before_subset (disk_before hs.porch_range.1 hx.2)
  have hd := ((through_resize hs.porch.live disk_inside).mpr h.disk).mono lim
  have ha : ofI (tx a e.1) = tx (qTime a) (resize a e).1 := by
    rw [inside_place (disk_inside h.disk.start), tx_zero, sp_tx]
    rfl
  have hb : beacon s b = tx (qTime b) (resize b ((s.red b).1, p)).1 := by
    have he := inside_place (disk_inside h.disk.finish)
    rw [h.red, tx_zero, sp_tx] at he
    exact he
  have he := ray_resize hs.porch.live disk_inside h.disk
  rw [h.red] at he
  have hy : Hit r s (beacon s b) (resize b ((s.red b).1, p)).2 z := by
    apply rayOn_dir.mp
    simp only [resize, dir_smul (Real.exp_pos _)]
    exact rayOn_dir.mpr hz
  obtain ⟨hy, hpos⟩ := hy
  rw [hb, tx_zero, sp_tx, Prod.mk.eta, ← he] at hy hpos
  have ht := hd.trans hy
  rw [hd.lives.comp ht.lives] at hpos
  have hn : ReachX r s (tx a e.1) (resize a e).2 z := by
    constructor
    · rw [ha, tx_zero, sp_tx, Prod.mk.eta]; exact ht
    · rw [ha, tx_zero, sp_tx, Prod.mk.eta]; exact hpos
  apply reachX_dir.mp
  simpa only [resize, dir_smul (Real.exp_pos _)] using reachX_dir.mpr hn

lemma fake_red [SiteCore] [BeamAPI] (hs : Header φ r s) :
    Through s.fi (shell 0 Sector.R) a e b ∧
      ray s.fi a e b = ((s.red b).1, p) := by
  have hi := hs.beams.visionI h.sight
  have ht := (hi.fake.mp h.reach_red).through
  have he := hi.agree h.reach_red
  simp only [redAt, tx_zero, sp_tx, Prod.mk.eta] at ht he
  exact ⟨ht, he.symm.trans h.red⟩

lemma red_hit [SiteCore] [HeaderFace] [BeamAPI] [ChangeAPI] (hs : Header φ r s)
    {u} (hu : Hit r s (beacon s b) p (beacon s u)) : u = b := by
  have hd : rad (sp (redAt s u)) ≤ Sector.R := by
    rw [redAt, sp_tx]
    exact (band_red hs u).2.le.trans (by norm_num [Sector.R])
  have hx := (hs.beams.visionX h.sight).chamber.mpr ⟨h.reach_X hs hu, hd⟩
  have he := (hs.beams.visionI h.sight).hit.unique
    ⟨hx, red_gap hs u⟩ ⟨h.reach_red, red_gap hs b⟩
  simpa [redAt] using congrFun he 0

/-- For a red-to-site connection, use fake incidence from site
to red. For fixed endpoints this determines arrival direction. -/
lemma aim [SiteCore] [HeaderFace] [BeamAPI] [ChangeAPI] [Sheet.ArenaAPI]
    (hs : Header φ r s) (hz : rad (sp z) ≤ φ.rho)
    (hy : Hit r s (beacon s b) p (ofI z)) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hbd : 0 ≤ d * (b - z 0)) :
    (pRay s.fi (z 0) (sp z, Geometry.aim s.fi Sector.R d (sp z) (redAt s b)) b).2 = dir p := by
  have hr := hz.trans_lt hs.farm.rho_lt
  have ht : rad (sp z) ≤ Sector.R := hr.le.trans (by norm_num [Sector.R])
  have hi := (hs.beams.visionX h.sight).chamber.mpr ⟨h.reach_X hs hy, ht⟩
  obtain ⟨hs', he⟩ := (hs.beams.visionI h.sight).fake.mp hi
  rw [tx_zero, sp_tx, Prod.mk.eta] at hs' he
  obtain ⟨hf, hef⟩ := h.fake_red hs
  let q := (ray s.fi a e (z 0)).2
  have heq : ray s.fi a e (z 0) = (sp z, q) := Prod.ext he rfl
  have ht' := hs'.changeStart hf
  have hv := (hs'.lives.comp hf.lives).trans hef
  rw [heq] at ht' hv
  have hc : pRay s.fi (z 0) (sp z, dir q) b = ((s.red b).1, dir p) := by
    rw [show (sp z, dir q) = normed (sp z, q) from rfl, pRay_normed, pRay, hv]; rfl
  have hinc : Incidence s.fi Sector.R d z (dir q) (redAt s b) := by
    refine ⟨rad_dir ht'.lives.start.2, ?_, ?_, ?_⟩
    · rwa [redAt, tx_zero]
    · rw [redAt, tx_zero]; exact through_normed.mpr ht'
    · rw [redAt, tx_zero, sp_tx, ← pRay_fst, hc]
  have hne : redAt s b ≠ z := by
    rintro rfl
    rw [redAt, sp_tx] at hr
    exact (band_red hs b).1.not_ge (hr.le.trans (by norm_num))
  rw [hs.arena_f.aim_eq hd (hs.front.sectors.rail _ hz) hinc hne, hc]

end Backlight

namespace Lit

lemma thin [SiteCore] [HeaderFace] [BeamAPI] [ChangeAPI] [Sheet.ArenaAPI]
    (hs : Header φ r s) (hz : rad (sp z) ≤ φ.rho) :
    HNull 3 {p | Lit φ s b p ∧ Hit r s (beacon s b) p (ofI z)} := by
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 ≤ d * (b - z 0) := by
    rcases le_total b (z 0) with h|h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  apply thin_single_dir
  rintro p ⟨⟨a, e, he⟩, hp⟩ p' ⟨⟨a', e', he'⟩, hp'⟩
  exact (he.aim hs hz hp hd hd').symm.trans (he'.aim hs hz hp' hd hd')

end Lit

section
variable [SiteCore] [HeaderFace] [BeamAPI] [DiskPastAPI] (hs : Header φ r s)
include hs

lemma open_lit_at (ht : rad (sp z) < φ.rho) (hl : Sight φ s z p)
    (hr : ReachI s z p (redAt s b)) :
    ∃ q, ∀ᶠ q' in 𝓝 q, Lit φ s b q' := by
  have hlt := (hs.beams.visionI hl).hit_future hr (red_gap hs b)
  obtain ⟨hu, he⟩ := hr
  simp only [redAt, tx_zero, sp_tx] at hu he hlt
  let q := (ray s.i (z 0) (sp z, p) b).2
  have hq : q ≠ 0 := hu.lives.finish.2
  have heq : ray s.i (z 0) (sp z, p) b = ((s.red b).1, q) := Prod.ext he rfl
  have hd := hu.lives.rev
  have hb := hu.lives.back
  rw [heq] at hd hb
  let f v := ray s.i b ((s.red b).1, v) (z 0)
  have hf : Tendsto f (𝓝 q) (𝓝 (sp z, p)) := by
    rw [← hb]
    have hn : Tendsto (fun v => (b, ((s.red b).1, v), z 0)) (𝓝 q)
        (𝓝 (b, ((s.red b).1, q), z 0)) :=
      tendsto_const_nhds.prodMk_nhds
        ((tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds)
    simpa only [f, inputs, Function.comp_def] using hd.cd1.continuousAt.tendsto.comp hn
  rw [nhds_prod_eq] at hf
  have hz : Tendsto (fun v => tx (z 0) (f v).1) (𝓝 q) (𝓝 z) := by
    let g : V 3 → V 4 := tx (z 0)
    have hc : Continuous g := continuous_const.tx continuous_id
    simpa only [g, Function.comp_def, tx_sp] using (hc.tendsto _).comp hf.fst
  refine ⟨q, ?_⟩
  filter_upwards [(hz.prodMk_nhds hf.snd).eventually (hs.beams.sight_nhds hl),
    ((continuous_rad.tendsto _).comp hf.fst).eventually (Iic_mem_nhds ht),
    eventually_ne_nhds hq] with v hv hr hn
  have hu := through_disk hs (e := ((s.red b).1, v))
    ((band_red hs b).2.le.trans (by norm_num)) hn hlt.le
  exact ⟨z 0, f v, hlt, hv (by simpa only [sp_tx, Function.comp_apply] using hr),
    hu.rev, hu.lives.back⟩

lemma open_lit {S : Safety} (hv : S.Valid φ s) (b) :
    ∃ p, ∀ᶠ q in 𝓝 p, Lit φ s b q := by
  have hy : redAt s b ∈ s.sheet.recvRegion Sector.R 1 := by
    refine ⟨⟨rad_nonneg _, ?_⟩, fun he => False.elim (by norm_num at he)⟩
    rw [redAt, sp_tx]; exact (band_red hs b).2.le.trans (by norm_num [Sector.R])
  have ht : redAt s b ∉ S.tent := by
    intro hz
    have hr := (hv.tube_tent _ hz).trans hs.farm.rho_lt
    rw [redAt, sp_tx] at hr
    exact (band_red hs b).1.not_ge (hr.le.trans (by norm_num))
  obtain ⟨z, hz, -, p, hp, -, hl⟩ :=
    hv.cover_sight 1 abs_one _ hy (red_gap hs b).le ht
  exact open_lit_at hs (hv.tube_patch z hz) hl
    ((hs.beams.visionI hl).fake.mpr (RayOn.of_incidence hp))

lemma red_scout [ChangeAPI] [Sheet.LabelAPI] [EnvelopeAPI] {S : Safety}
    (hv : S.Valid φ s) (b) {U : Set (V 3)} (hu : HNull 3 U) :
    ∃ p ∉ U, Scout r s (beacon s b) p True ∧ Lit φ s b p ∧
      (∀ u, Hit r s (beacon s b) p (beacon s u) → u = b) ∧
      (∀ z ∈ Sector.zone φ.locus, ¬ Hit r s (beacon s b) p z) := by
  obtain ⟨p, hp⟩ := open_lit hs hv b
  obtain ⟨_, _, hl⟩ := hp.self_of_nhds
  obtain ⟨q, hne, hq⟩ := ((hl.varies hs).and_eventually hp.eventually_nhds).exists
  obtain ⟨_, _, hl'⟩ := hq.self_of_nhds
  have hc : ContinuousAt (fun q => s.sheet.label s.i b ((s.red b).1, q)) q :=
    (hl'.diff hs).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨v, hgood, hlight, hd⟩ := ((avoid_thin hu q).and_eventually
    (hq.and (hc.eventually_ne hne))).exists
  obtain ⟨a, e, hb⟩ := hlight
  exact ⟨v, hgood, hb.scout hs hd, ⟨a, e, hb⟩, fun _ => hb.red_hit hs,
    fun _ hz hy => (hs.beams.visionX hb.sight).avoids (hb.reach_X hs hy) hz⟩

end

/-! ## Focus clearance -/

/-- Iterate introductions under `Ev`. -/
scoped macro "pull_ev " "[" xs:ident* "]" : tactic => do
  let ts ← xs.mapM fun x =>
    `(tactic| ((first | apply ev_forall.mpr | apply ev_imp.mpr); intro $x:ident))
  `(tactic| ($ts:tactic*))

namespace Light

/-- Internal clearance test. -/
def Pass (φ : Farm) (r : ℝ) (s : Shell) (b : ℝ) (Z : Set (V 4)) (p : V 3)
    (t : Shell) (A : ℝ) : Prop :=
  ∀ B ≥ A, ∀ u, |u - b| ≤ A⁻¹ → ∀ v, dist (dir v) (dir p) ≤ 2 * A⁻¹ →
    rad v * rad (beacon t u) = 1 →
    (∀ c ∈ Icc (cut 0.182) (cut r), ∀ h,
      Flight.Good c B (rate φ.θ.S) (met t.g) h (beacon t u) v) ∧
    (∀ y, Hit r t (beacon t u) v y →
      (∀ z ∈ Z, ∀ w, dist w z ≤ A⁻¹ →
        ∀ i, ¬ Around B⁻¹ (repeatAt s i w) y) ∧
      (∀ i ≠ 0, rad (repeatAt s i (beacon t u)) ≤
        cost B (rate φ.θ.S) (beacon t u) (y 0) * dist y (repeatAt s i (beacon t u))))

variable {Z : Set (V 4)}

/-- A suitable direction through red (no need for normalization). -/
structure Pick (r : ℝ) (s : Shell) (b : ℝ) (Z : Set (V 4)) (p : V 3) : Prop where
  scout : Scout r s (beacon s b) p True
  red {u} : Hit r s (beacon s b) p (beacon s u) → u = b
  avoids {z : V 4} : z ∈ Z → ∀ i, ¬ Hit r s (beacon s b) p (repeatAt s i z)

lemma pick [SiteCore] [HeaderFace] [BeamAPI] [DiskPastAPI] [ChangeAPI]
    [Sheet.ArenaAPI] [Sheet.LabelAPI] [EnvelopeAPI]
    (hs : Header φ r s) {S : Safety} (hv : S.Valid φ s)
    (hf : Z.Finite) (hz : Z ⊆ Sector.tube φ.rho) (b) :
    ∃ p, Pick r s b Z p := by
  let U (z : V 4) (i : ℤ) :=
    {p | Lit φ s b p ∧ Hit r s (beacon s b) p (repeatAt s i z)}
  have hthin (z : V 4) (he : z ∈ Z) (i : ℤ) : HNull 3 (U z i) := by
    unfold U
    obtain ⟨hd, hr⟩ := hz he
    rw [← ofI_toI hd, ← tx_sp (toI z), again_I]
    exact Lit.thin hs (by rw [sp_tx]; exact hr)
  have := hf.fintype
  obtain ⟨p, hp, hs, hl, hr, -⟩ := red_scout hs hv b
    (HNull.iUnion fun z : Z => HNull.iUnion (hthin z z.property))
  exact ⟨p, hs, hr _, fun h i he =>
    hp (mem_iUnion.mpr ⟨⟨_, h⟩, mem_iUnion.mpr ⟨i, hl, he⟩⟩)⟩

lemma not_around {z y : Hy (V 4)} {B : Hy ℝ} (hb : Near atTop B)
    (hz : Ev (0 < rad y)) (h : rad z ≲ dist y z) :
    Ev (¬ Around B⁻¹ z y) := by
  obtain ⟨C, hc, h⟩ := h
  filter_upwards [h, hz, hb.mem (Ioi_mem_atTop C)] with _ hd hz hb
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (rad_nonneg _)] at hd
  have hy : 0 < dist y z := by
    refine dist_pos.mpr fun he => hz.not_ge ?_
    simpa only [he, dist_self, mul_zero] using hd
  rw [Around, ← dist_eq_norm, not_le]
  exact (inv_mul_lt_iff₀ (hc.trans hb)).mpr (hd.trans_lt (mul_lt_mul_of_pos_right hb hy))

section

variable [SiteCore] [HeaderStrong] [HeaderFace] [BeamAPI] [DiskPastAPI] [ChangeAPI]
  [Sheet.LabelAPI] [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API]
  (hs : Header φ r s) (hp : Pick r s b Z p)
  {t : Hy Shell} (ht : StrongShell φ uf (@t) s)

include hs hp ht

lemma test (hf : Z.Finite) (hz : Z ⊆ Sector.tube φ.rho)
    {A : Hy ℝ} (ha : Near atTop A) :
    Ev (Pass φ r s b Z p t A) := by
  unfold Pass
  pull_ev [B hB u hu v hv hn]
  have htiny : A⁻¹ ≺ 1 := near_zero_iff.mp (ha.map tendsto_inv_atTop_zero)
  have hb : Near atTop B := tendsto_atTop_mono' _ hB ha
  have hu' : Near (𝓝 b) u :=
    near_nhds_iff.mpr ((smaller (.of_forall dist_nonneg) hu).trans_strict htiny)
  have hv' : Near (𝓝 (dir p)) (dir v) :=
    near_nhds_iff.mpr ((smaller (.of_forall dist_nonneg) hv).trans_strict (by ugrow [htiny]))
  have hx := red_rock hs ht hu'
  apply ev_and.mpr
  constructor
  · filter_upwards [good hs hp.scout ht hx.near hv' hn hb] with _ hg
    exact fun c hc => hg c ⟨hc.1, hc.2.trans (cap_ok hs).2⟩ _ le_rfl
  pull_ev [y hy]
  obtain ⟨v', hv'', hy'⟩ := same_dir hp.scout.ne hv' hy
  apply ev_and.mpr
  constructor
  · pull_ev [z hz' w hw i]
    apply not_around hb (hy.mono fun h => rad_pos_iff.mpr h.mem.1)
    obtain ⟨z₀, hz₀, he⟩ := finite_choice hf hz'
    obtain ⟨hd, hr⟩ := hz hz₀
    have hr' : rad (sp (toI z₀)) ∉ Icc 0.0995 0.104 :=
      fun h => ((le_trans hr hs.farm.rho_lt.le).trans_lt (by norm_num)).not_ge h.1
    have hw' : Near (𝓝 z₀) w := by
      have hdw : Ev (dist w z₀ ≤ A⁻¹) := filter_all _ => by rw [← ¡he]; exact ¡hw
      exact near_nhds_iff.mpr ((Bound.of_le (.of_forall dist_nonneg) hdw).trans_strict htiny)
    have H : Drift φ r s (beacon s b) p False t (beacon t u) y v' 0 :=
      ⟨hs, scout_sails hp.scout.early hp.scout.sails, ht, hx.near, hv'', hy', le_rfl,
       False.elim⟩
    by_contra hh
    obtain ⟨i₀, -, h, -⟩ := H.impact (band_rock H.headers hw' hd hr') (j := @i)
      (by simpa only [toll, zero_mul, Real.exp_zero, one_mul, StrictBound])
    exact hp.avoids hz₀ i₀ h
  · pull_ev [i hi]
    apply pay hb (.of_forall dist_nonneg)
    by_contra hh
    have H : Drift φ r s (beacon s b) p True t (beacon t u) y v' (rate φ.θ.S) :=
      ⟨hs, hp.scout, ht, hx.near, hv'', hy', rate_nn _, fun _ => rfl⟩
    obtain ⟨i₀, he, h, -⟩ := H.impact hx hh
    rw [beacon_shift hs] at h
    have hi₀ : i₀ ≠ 0 := ev_const.mp (filter_all _ => by rw [← ¡he]; exact ¡hi)
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hi₀) hs.P_pos.ne')
      (sub_eq_self.mp (hp.red h))

end

lemma applied {t : Shell} {A B : ℝ} (h : Pass φ r s b Z p t A)
    (ha : 1 < A) (hb : A ≤ B)
    (d : Kit) (hg : d.g = t.g) (he : d.period = s.p)
    (hc : d.mid ∈ Icc (cut 0.182) (cut r))
    (hz : ∀ j ∈ d.slots, ∃ z ∈ Z, dist (d.v j).x z ≤ A⁻¹)
    (u) (hu : |u - b| ≤ A⁻¹) (hx : d.red.x = beacon t u)
    (c : Flash) (hf : dist (dir (sp (d.red.k (dir c.ξ)))) (dir p) < A⁻¹) :
    d.FocusGood φ.θ.S B c := by
  intro v hv hn l
  have hd : dist (dir v) (dir p) ≤ 2*A⁻¹ := by
    rw [two_mul]
    rw [← dist_eq_norm] at hn
    exact (dist_triangle ..).trans (add_le_add
      (hn.trans (inv_anti₀ (zero_lt_one.trans ha) hb)) hf.le)
  rw [hx] at hv
  obtain ⟨hgood, hh⟩ := h B hb u hu v hd hv
  rw [hg, hx]
  refine ⟨hgood _ hc l, ?_⟩
  intro q hq
  let y := pos (met t.g) (beacon t u) v q
  have hr : Hit r t (beacon t u) v y :=
    RayOn.of_through (hq.2.mono fun _ hz => ⟨hz.1, hz.2.trans hc.2⟩)
  obtain ⟨hs, hr'⟩ := hh y hr
  constructor
  · intro i hi
    obtain ⟨z, hz, hw⟩ := hz _ hi
    rw [Kit.vertex, he]
    exact hs z hz _ hw i.2
  · intro n hn
    rw [Kit.redLift, he, hx, ← dist_eq_norm]
    simpa only [y, pos, tx_zero, repeatAt] using hr' n hn

lemma makeFocus [SiteCore] [HeaderStrong] [HeaderFace] [BeamAPI] [DiskPastAPI] [ChangeAPI]
    [Sheet.LabelAPI] [EnvelopeAPI] [Sheet.GentleHighAPI] [Sector.API] [Sheet.ArenaAPI] :
    FocusClearAPI := by
  constructor
  intro φ r s S hs hv Z hf hz b ι l t ht
  obtain ⟨p, hp⟩ := pick hs hv hf hz b
  obtain ⟨L, hL, hle, ht⟩ := ht.coarsen.exists
  have hh : ∀ᶠ a : ℝ × ι in atTop ×ˢ L, Pass φ r s b Z p (t a.2) a.1 := by
    refine eventually_iff_near.mpr fun a ha => ?_
    exact test hs hp (ht.reindex (ha.map tendsto_snd)) hf hz (ha.map tendsto_fst)
  obtain ⟨A, ha, he⟩ := ((eventually_gt_atTop 1).and hh.curry).exists
  have hc := Metric.mem_ball_self (x := dir p) (inv_pos.mpr (zero_lt_one.trans ha))
  refine ⟨_, Metric.isOpen_ball, ⟨_, hc, rad_dir hp.scout.ne⟩, A, ha, ?_⟩
  exact (he.filter_mono hle).mono fun _ h _ hb => applied h ha hb

end Light
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Reef.Light.makeFocus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Reef
