module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.RaySilver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Radial changes of variables and window preparation

For angular forcing in ADS ysoft and xray. We recenter at the marked
day, using the exact density that results from changing the launch angle.
The same density will be used for a clearing approximation by empty rays.

* `Turn`: changes of the angle variable. Use the Jacobian in ambient
  coordinates, on extending the change along radii.
* `reset`: recentered density. Use the *backward* momentum map; both
  the angle Jacobian and energy factor are then subject to favorable estimates.
* Window bounds, for days and also partial launch windows.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix RealArith

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open WGeo Null Packet
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped Real Years.TimePrice Bay

/-! ## Changes of angle -/

/-- Extension along radii. -/
def spin (f : S2 → S2) (p : V 3) : V 3 :=
  rad p • (f (sph.toSph p)).1

def fee (f : S2 → S2) (n : S2) : ℝ :=
  |(fderiv ℝ (spin f) n.1).det|

def SpinC (f : S2 → S2) : Prop :=
  ∀ p : V 3, p ≠ 0 → ContDiffAt ℝ 1 (spin f) p

structure Turn (f : S2 → S2) : Prop where
  cd : SpinC f
  bij : Function.Bijective (spin f)

variable {f g : S2 → S2}

lemma spin_zero : spin f 0 = 0 := by rw [spin, rad_zero, zero_smul]

lemma spin_rad (f : S2 → S2) (p : V 3) : rad (spin f p) = rad p := by
  rw [spin, rad_smul, abs_of_nonneg (rad_nonneg p), rad_eq_one.mpr (f _).2, mul_one]

lemma tos_n (n : S2) : sph.toSph n.1 = n := sph.toSph_incl n
lemma ne_n (n : S2) : n.1 ≠ 0 := sph.incl_ne_zero _
lemma rad_n (n : S2) : rad n.1 = 1 := rad_eq_one.mpr n.2
lemma rad_tos (p : V 3) : rad p • (sph.toSph p).1 = p := sph.rad_smul_incl_toSph p

lemma spin_n (f : S2 → S2) (n : S2) : spin f n.1 = (f n).1 := by
  rw [spin, rad_n, tos_n, one_smul]

lemma spin_ne {p : V 3} (hp : p ≠ 0) : spin f p ≠ 0 := by
  rw [←rad_pos_iff, spin_rad]; exact rad_pos_iff.mpr hp

lemma tos_spin {p : V 3} (hp : p ≠ 0) : sph.toSph (spin f p) = f (sph.toSph p) := by
  rw [spin, sph.toSph_smul (rad_pos_iff.mpr hp), tos_n]

lemma spin_leftInv (h : Function.LeftInverse g f) :
    Function.LeftInverse (spin g) (spin f) := by
  intro p
  rcases eq_or_ne p 0 with rfl|hp
  · rw [spin_zero, spin_zero]
  rw [spin, spin_rad, tos_spin hp, h, rad_tos]

lemma spin_scale {r : ℝ} (hr : 0 < r) (p : V 3) :
    spin f (r • p) = r • spin f p := by
  rw [spin, spin, rad_smul, abs_of_pos hr, mul_smul, sph.toSph_smul hr]

namespace SpinC

lemma diff (h : SpinC f) {p : V 3} (hp : p ≠ 0) :
    DifferentiableAt ℝ (spin f) p := (h p hp).differentiableAt one_ne_zero

lemma fd_scale (h : SpinC f) {r : ℝ} (hr : 0 < r) {p : V 3} (hp : p ≠ 0) :
    fderiv ℝ (spin f) (r • p) = fderiv ℝ (spin f) p := by
  let L := r • ContinuousLinearMap.id ℝ (V 3)
  have ht := (h.diff (smul_ne_zero hr.ne' hp)).hasFDerivAt.comp p L.hasFDerivAt
  have he : spin f ∘ (r • ·) = L ∘ spin f := funext (spin_scale hr)
  rw [he] at ht
  have hd := ht.unique (L.hasFDerivAt.comp p (h.diff hp).hasFDerivAt)
  apply ContinuousLinearMap.ext
  intro v
  apply smul_right_injective _ hr.ne'
  beta_reduce
  rw [←map_smul]; exact DFunLike.congr_fun hd v

lemma fd_tos (h : SpinC f) {p : V 3} (hp : p ≠ 0) :
    fderiv ℝ (spin f) (sph.toSph p).1 = fderiv ℝ (spin f) p := by
  rw [←h.fd_scale (rad_pos_iff.mpr hp) (ne_n _), rad_tos]

lemma cts (h : SpinC f) : Continuous f := by
  rw [continuous_induced_rng]
  exact (continuous_iff_continuousAt.mpr fun n : S2 =>
    (h _ (ne_n n)).continuousAt.comp continuous_subtype_val.continuousAt).congr (spin_n f)

lemma cts_fee (h : SpinC f) : Continuous (fee f) :=
  (ContinuousLinearMap.continuous_det.comp (continuous_iff_continuousAt.mpr fun n : S2 =>
    ((h _ (ne_n n)).continuousAt_fderiv one_ne_zero).comp
      continuous_subtype_val.continuousAt)).abs

lemma det_ne (hf : SpinC f) (hg : SpinC g) (h : Function.LeftInverse g f)
    {p : V 3} (hp : p ≠ 0) : (fderiv ℝ (spin f) p).det ≠ 0 := by
  let L := fderiv ℝ (spin g) (spin f p)
  have hd := fderiv_comp p (hg.diff (spin_ne (f := f) hp)) (hf.diff hp)
  rw [show spin g ∘ spin f = id from funext (spin_leftInv h), fderiv_id] at hd
  intro he
  have heq : (1 : ℝ) = 0 := calc
    _ = (ContinuousLinearMap.id ℝ (V 3)).det := LinearMap.det_id.symm
    _ = L.det * (fderiv ℝ (spin f) p).det := by rw [hd]; exact LinearMap.det_comp ..
    _ = 0 := by rw [he, mul_zero]
  exact one_ne_zero heq
end SpinC

private def disk : Set (V 3) := rad ⁻¹' Ioo 0 1
private lemma disk_meas : MeasurableSet disk := Round.meas_rad measurableSet_Ioo

lemma tos_meas : Measurable (sph.toSph : V 3 → S2) :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hp =>
    (sph.continuousAt_toSph hp).continuousWithinAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ENNReal in
private lemma integral_disk {F : S2 → E} (hm : StronglyMeasurable F) :
    (∫ n, F n ∂area2) = (3:ℝ≥0∞).toReal • ∫ p in disk, F (sph.toSph p) := by
  have h := (sph.mp_incl (n := 2)).integral_comp sph.me_incl (F ∘ sph.toSph)
  simp only [Function.comp_apply, sph.toSph_incl] at h
  rw [show area2 = sph.area 2 from rfl, h]
  have he : volume.restrict (rad ⁻¹' Iio 1) = volume.restrict disk := by
    apply Measure.restrict_congr_set
    filter_upwards [show ∀ᵐ p : V 3 ∂volume, p ≠ 0 by simp [ae_iff]] with p hp
    exact propext ⟨fun h => ⟨rad_pos_iff.mpr hp, h⟩, fun h => h.2⟩
  change (∫ p, F (sph.toSph p) ∂(roundArea 3)) = _
  rw [roundArea, he, integral_smul_measure, Nat.cast_ofNat]
  rw [integral_map (f := fun p : V 3 => F (sph.toSph p)) Round.meas_dir.aemeasurable
    (hm.comp_measurable tos_meas).aestronglyMeasurable]
  refine congrArg _ (setIntegral_congr_fun disk_meas fun p hp => ?_)
  rw [←sph.incl_toSph (rad_pos_iff.mp hp.1), sph.toSph_incl]

lemma Turn.integral (h : Turn f) {F : S2 → E} (hm : StronglyMeasurable F) :
    (∫ n, F n ∂area2) = ∫ n, fee f n • F (f n) ∂area2 := by
  have hm' : StronglyMeasurable (fun n => fee f n • F (f n)) :=
    h.cd.cts_fee.stronglyMeasurable.smul (hm.comp_measurable h.cd.cts.measurable)
  rw [integral_disk hm, integral_disk hm']
  have hd : spin f '' disk = disk := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      change rad _ ∈ Ioo 0 1
      rwa [spin_rad]
    · obtain ⟨p, rfl⟩ := h.bij.2 x
      exact ⟨p, by change rad _ ∈ Ioo 0 1; rwa [←spin_rad f p], rfl⟩
  apply congrArg
  have hi := integral_image_eq_integral_abs_det_fderiv_smul volume disk_meas
    (fun p hp => (h.cd.diff (rad_pos_iff.mp hp.1)).hasFDerivAt.hasFDerivWithinAt)
    h.bij.1.injOn (fun p => F (sph.toSph p))
  rw [hd] at hi
  rw [hi]
  refine setIntegral_congr_fun disk_meas fun p hp => ?_
  have hn := rad_pos_iff.mp hp.1
  rw [tos_spin hn, fee, h.cd.fd_tos hn]

lemma cap_area (n : S2) (r : ℝ) :
    area2.real (Metric.closedBall n r) ≤ (2 * π) * (2 * r^2) := by
  let z (m : S2) := n.1 ⬝ᵥ m.1
  let I := Icc (1 - 2 * r^2) 1
  have sub : Metric.closedBall n r ⊆ z ⁻¹' I := by
    intro m hm
    have h := Metric.mem_closedBall.mp hm
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at h
    have hb : rad (n.1 - m.1) ≤ 2 * r := (rad_le _).trans <|
      mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) h (norm_nonneg _) (by norm_num)
    have he := rad_sq (n.1 - m.1)
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, n.2, m.2, dotProduct_comm m.1] at he
    constructor
    · change _ ≤ _ ⬝ᵥ _
      rarith [he, pow_le_pow_left₀ (rad_nonneg _) hb 2]
    · change _ ⬝ᵥ _ ≤ _
      rarith [he, sq_nonneg (rad (n.1 - m.1))]
  have mp : MeasurePreserving z area2 _ :=
    (Round.height (rad_n n)).comp sph.mp_incl
  apply (measureReal_mono sub).trans
  rw [mp.measureReal_preimage measurableSet_Icc.nullMeasurableSet, Measure.real,
    Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Measure.restrict_apply measurableSet_Icc]
  apply (measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne).trans
  rw [Real.volume_real_Icc_of_le (by rarith [sq_nonneg r])]
  rarith

/-! ## Jet pricing lemmas -/

section
variable {b : Budget} {x : Hy E} {F G : Hy (E → ℝ)}

lemma mulJet (h : AllJetAt b 1 F x) (j : AllJetAt b 1 G x) :
    AllJetAt b 1 (fun y => F y * G y) x := by
  simpa only [one_mul] using h.mul j

private lemma detJet {A : Hy (E → V 3 →L[ℝ] V 3)} (h : AllJetAt b 1 A x) :
    AllJetAt b 1 (fun y => (A y).det) x := by
  let m (a : V 3 →L[ℝ] V 3) : Mat 3 3 := LinearMap.toMatrix' a.toLinearMap
  have e (a) : a.det = (m a).det := (LinearMap.det_toMatrix' _).symm
  have s (i j : Fin 3) : AllJetAt b 1 (fun y => m (A y) i j) x := by
    simp only [m, LinearMap.toMatrix'_apply]
    have hp : ‖(Pi.single j 1 : V 3)‖ ≲[b] 1 := by price []
    simpa only [one_mul] using! (h.clm_apply_const hp).apply i
  have t (i j k : Fin 3) :=
    mulJet (mulJet (s 0 i) (s 1 j)) (s 2 k)
  simp only [e, Matrix.det_fin_three]
  exact (((((t _ _ _).sub (t _ _ _)).sub (t _ _ _)).add (t _ _ _)).add (t _ _ _)).sub (t _ _ _)

private lemma absJet (h : AllJetAt b 1 F x) (ne : Ev (F x ≠ 0)) :
    AllJetAt b 1 (fun y => |F y|) x := by
  have e : Ev (F x < 0 ∨ 0 < F x) := by filter_upwards [ne] with i h using lt_or_gt_of_ne h
  rcases ev_or.mp e with en|ep
  · apply h.neg.congr
    filter_upwards [(h 0).cd, en] with i hi hn
    exact (hi.continuousAt.eventually (gt_mem_nhds hn)).mono fun _ hy => abs_of_neg hy
  · apply h.congr
    filter_upwards [(h 0).cd, ep] with i hi hn
    exact (hi.continuousAt.eventually (lt_mem_nhds hn)).mono fun _ hy => abs_of_pos hy
end

def tor (p : V 3) := (sph.toSph p).1

lemma tor_n (n : S2) : tor n.1 = n.1 := congrArg Subtype.val (tos_n _)

lemma cd_tor {k : ℕ∞ω} {p : V 3} (hp : p ≠ 0) : ContDiffAt ℝ k tor p :=
  (contDiffAt_dir hp).congr_of_eventuallyEq (sph.eventually_incl_toSph hp)

lemma sphereJet {b : Budget} (n : Hy S2) {F : V 3 → E}
    (h : ∀ p, p ≠ 0 → ContDiffAt ℝ ∞ F p) : AllJetAt b 1 F n.1 := by
  have hc : IsCompact (range (Subtype.val : S2 → V 3)) :=
    isCompact_range continuous_subtype_val
  exact AllJetAt.of_compact hc (by rintro _ ⟨n, rfl⟩; exact h _ (ne_n _))
    (by filter_upwards with i using mem_range_self n)

lemma torJet {b : Budget} (n : Hy S2) : AllJetAt b 1 tor n.1 :=
  sphereJet _ (fun _ hp => cd_tor hp)

lemma composeTor {b : Budget} {n : Hy S2} {F : Hy (V 3 → E)}
    (h : AllJetAt b 1 F n.1) : AllJetAt b 1 (fun p => F (tor p)) n.1 :=
  (torJet n).comp_left (h.congr_point (by filter_upwards with i using (tor_n _).symm))

/-! ## Angular windows -/

/-- Energy and direction on rays through a vertex. -/
structure Stream where
  e : ℝ → S2 → ℝ
  u : ℝ → S2 → S2

def Stream.still : Stream := ⟨fun _ _ => 1, fun _ => id⟩

def launchPt (n : S2) : Ray.Point := (1, n.1)
lemma launchNe (n : S2) : (launchPt n).2 ≠ 0 := ne_n n

def northPt (g : Ray.Metric) (s t : ℝ) (n : S2) :=
  Ray.flow g .pos s t (launchPt n)

def stream (g : Ray.Metric) (s : ℝ) : Stream where
  e t n := rad (northPt g s t n).2
  u t n := sph.toSph (northPt g s t n).2

structure Cloud extends Stream where
  γ : ℝ → Dens

def Cloud.wt (a : Cloud) (t : ℝ) (n : S2) : ℝ :=
  a.γ t n * a.e t n

/-- Integral along rays and launch angles. -/
def Cloud.avg (a : Cloud) (F : ℝ → S2 → E) : E :=
  ∫ n : S2, (∫ t, a.wt t n • F t (a.u t n)) ∂area2

structure Passage (a b : Cloud) (f : S2 → S2) : Prop where
  turn : Turn f
  u (t : ℝ) (n : S2) : a.u t (f n) = b.u t n
  wt (t : ℝ) (n : S2) : fee f n * a.wt t (f n) = b.wt t n

namespace Reset

def bus (g : Ray.Metric) (i j : ℤ) (n : S2) : S2 :=
  sph.toSph (Ray.mark g i j n.1)

section

variable [Ray.FlowTheory] {g : Ray.Metric} (hg : Ray.Good g)
include hg

lemma mark_ne (i j : ℤ) {p : V 3} (hp : p ≠ 0) : Ray.mark g i j p ≠ 0 :=
  hg.flow_ne .pos _ _ hp

lemma ticket_pos (i j : ℤ) (n : S2) : 0 < rad (Ray.mark g i j n.1) :=
  rad_pos_iff.mpr (mark_ne hg _ _ (ne_n _))

variable {T : ℝ} (ret : Ray.Returns g T) {i j : ℤ}
  (hi : |Yard.time i| ≤ T) (hj : |Yard.time j| ≤ T)
include ret hi hj

lemma leftInv : Function.LeftInverse (bus g j i) (bus g i j) := by
  intro n
  let m := bus g i j n
  let r := rad (Ray.mark g i j n.1)
  have hr : 0 < r := ticket_pos hg i j n
  have he := congrArg Prod.snd
    (hg.flow_smul .pos (Yard.time j) (Yard.time i) (launchNe m) hr)
  change Ray.mark g j i (r • m.1) = r • Ray.mark g j i m.1 at he
  rw [show r • m.1 = _ from rad_tos _, ret.cocycle hi hj hi _ (ne_n n)] at he
  have e : Ray.mark g i i n.1 = n.1 :=
    congrArg Prod.snd (hg.flow_self .pos _ (launchNe n))
  change sph.toSph (Ray.mark g j i m.1) = _
  rw [← sph.toSph_smul hr, ←he, e, tos_n]

lemma turn : Turn (bus g i j) where
  bij := ⟨(spin_leftInv (leftInv hg ret hi hj)).injective,
    (spin_leftInv (leftInv hg ret hj hi)).surjective⟩
  cd p hp := by
    have hc := (ret.smooth hi hj _ (ne_n (sph.toSph p))).comp p (cd_tor hp)
    have hd := (cd_tor (mark_ne hg i j (ne_n _))).comp p hc
    exact ((contDiffAt_rad hp).smul hd).of_le (by simp)

lemma cd_view {p : V 3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (Ray.view ∘ Ray.mark g i j) p :=
  have hn := mark_ne hg i j hp
  ((contDiffAt_dir hn).prodMk
    ((contDiffAt_rad hn).inv (rad_pos_iff.mpr hn).ne')).comp p
      (ret.smooth hi hj p hp)

lemma travel (he : (j - i) % 2 = 0) (t : ℝ) (n : S2) :
    (stream g (Yard.time j)).u t (bus g i j n) = (stream g (Yard.time i)).u t n ∧
    (stream g (Yard.time j)).e t (bus g i j n) =
      (rad (Ray.mark g i j n.1))⁻¹ * (stream g (Yard.time i)).e t n := by
  let m := bus g i j n
  let r := rad (Ray.mark g i j n.1)
  have hr : 0 < r := ticket_pos hg _ _ _
  have f : Ray.flow g .pos (Yard.time i) (Yard.time j) (launchPt n) =
      ((launchPt m).1, r • (launchPt m).2) := by
    rw [launchPt, ret.ray hi hj _ (.inl rfl) _ (ne_n _), ite_eq_left he]
    exact Prod.ext rfl (rad_tos _).symm
  have e := hg.flow_comp .pos (Yard.time i) (Yard.time j) t (launchNe n)
  rw [f, hg.flow_smul _ _ _ (launchNe _) hr] at e
  simp only [stream, northPt, ←e, sph.toSph_smul hr, rad_smul, abs_of_pos hr]
  exact ⟨rfl, (inv_mul_cancel_left₀ hr.ne' _).symm⟩
end
end Reset

open Reset

def back (g : Ray.Metric) (j : ℕ) : S2 → S2 := bus g (2*j) 0

/-- Launch density transferred to the day of the window. -/
def reset (g : Ray.Metric) (j : ℕ) (ρ : Dens) : Dens :=
  fun n => fee (back g j) n * ρ (back g j n) * (rad (Ray.mark g (2*j) 0 n.1))⁻¹

lemma date_mark (j : ℕ) : date j = Yard.time (2*j) := by
  unfold date Yard.time; push_cast; rarith

lemma time_zero : Yard.time 0 = 0 := by simp [Yard.time]

lemma passage_reset [Ray.FlowTheory] {g : Ray.Metric} (hg : Ray.Good g)
    {T : ℝ} (ret : Ray.Returns g T) {j : ℕ} (hj : |date j| ≤ T) (ρ : Dens) :
    Passage ⟨stream g 0, pulse j ρ⟩
      ⟨stream g (date j), pulse j (reset g j ρ)⟩ (back g j) := by
  rw [date_mark] at hj ⊢
  have hz : |Yard.time 0| ≤ T := by rw [time_zero, abs_zero]; exact (abs_nonneg _).trans hj
  have e := travel hg ret hj hz (by omega)
  rw [time_zero] at e
  refine ⟨turn hg ret hj hz, fun t n => (e t n).1, fun t n => ?_⟩
  simp only [Cloud.wt, pulse, back, (e t n).2, reset]
  rarith

namespace Reset

variable [Request] [Design] [Scene] [Pace] [Ray.FlowTheory]

structure Ready (g : Hy Ray.Metric) (j : Hy ℕ) (T : Hy ℝ) : Prop where
  optics : Ray.Optics g T
  fits : Ev (|date j| ≤ T)
  speed : Ev (sigma * date j ≤ 2 * -Real.log m)

namespace Ready
variable {g : Hy Ray.Metric} {T : Hy ℝ} {j : Hy ℕ} (h : Ready g j T)
include h

omit [Ray.FlowTheory] in
lemma times : Ev (|Yard.time (2*j)| ≤ T ∧ |Yard.time 0| ≤ T) := by
  filter_upwards [h.fits] with i ht
  rw [←date_mark, time_zero, abs_zero]
  exact ⟨ht, (abs_nonneg _).trans ht⟩

variable [Sparse]

lemma viewJet (n : Hy S2) :
    AllJetAt puff 1 (Ray.view ∘ Ray.mark g (2*j) 0) n.1 := by
  intro k
  obtain ⟨a, ha⟩ := h.optics.view k
  apply JetAt.of_bound (B := d^(-a)) (by price [])
  filter_upwards [ha, h.times, h.speed, h.optics.close.good, h.optics.returns] with
    i hai ht hs hg ret
  refine ⟨(cd_view hg ret ht.1 ht.2 (ne_n n)).of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  apply hai _ _ ht.1 ht.2 (by omega)
    (by rwa [time_zero, ←date_mark, sub_zero])
  rw [Ray.InBand, rad_n]
  norm_num

lemma backJet (n : Hy S2) :
    AllJetAt puff 1 (fun p => (back g j (sph.toSph p)).1) n.1 := by
  apply (composeTor (h.viewJet n).fst).congr
  filter_upwards [h.optics.close.good] with i hi
  exact Eventually.of_forall fun p => sph.incl_toSph (mark_ne hi _ _ (ne_n (sph.toSph p)))

lemma feeJet (n : Hy S2) :
    AllJetAt puff 1 (fee (back g j) ∘ sph.toSph) n.1 := by
  have hr : AllJetAt puff 1 rad n.1 := sphereJet n fun _ => contDiffAt_rad
  have hb : AllJetAt puff 1 (spin (back g j)) n.1 := by
    simpa only [one_mul] using! hr.smul (h.backJet n)
  apply composeTor (F := fun p => |(fderiv ℝ (spin (back g j)) p).det|)
  apply absJet (detJet hb.fderiv)
  filter_upwards [h.times, h.optics.close.good, h.optics.returns] with i ht hg ret
  exact (turn hg ret ht.1 ht.2).cd.det_ne (turn hg ret ht.2 ht.1).cd
    (leftInv hg ret ht.1 ht.2) (ne_n n)

lemma spray {ρ : Hy Dens} (hr : Spray ρ) : Spray (reset g j ρ) where
  jets n := by
    have hb : AllJetAt puff 1 (fun p => ρ (back g j (sph.toSph p))) n.1 := by
      apply ((h.backJet n).comp_left (hr.jets _)).congr
      filter_upwards with i
      exact Eventually.of_forall fun p => congrArg ρ (tos_n _).symm
    exact mulJet (mulJet (h.feeJet n) hb) (composeTor (h.viewJet n).snd)

end Ready
end Reset

lemma ready_day [Request] [Design] [Scene] [Pace] [Yard]
    [YardOptics] [Timing] [Sparse] {j : Hy ℕ}
    (hj : Ev (j ∈ Finset.Ico 10 pulseDay)) : Ready Yard.dome j Yard.span := by
  have ht : Ev (0 ≤ date j ∧ date j ≤ fullT) := by
    filter_upwards [hj, pulseDay_early] with i hi he
    unfold date
    have hl : (j:ℝ) ≤ pulseDay := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
    constructor
    · positivity
    · rarith [he, hl * Real.pi_pos, Real.pi_pos * (show 0 ≤ (pulseDay:ℝ) by positivity)]
  refine ⟨YardOptics.circ, ?_, ?_⟩
  · unfold Yard.span; price [ht, Timing.full]
  · have hb : Ev ((1-gam)* -Real.log m ≤ 2 * -Real.log m) := by price []
    filter_upwards [ht, sigma_pos, hb] with i hi hs hb
    exact le_trans (by rw [mul_comm]; exact (le_div_iff₀ hs).mp hi.2) hb

/-! ## Windows -/

lemma jetLip {b : Budget} {F : Hy (ℝ × V 3 → E)} {t : Hy ℝ}
    (h : ∀ n : Hy S2, AllJetAt b 1 F (t, n.1)) (x y : Hy S2) :
    ‖F (t, x.1) - F (t, y.1)‖ ≲[b] dist x y := by
  have hc : IsCompact {p : V 3 | rad p ∈ Icc (1/2) 2} :=
    (isCompact_rad_le 2).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ hp => hp.2)
  let G : Hy (V 3 → E) := fun p => F (t, tor p)
  obtain ⟨C, hC, -, hj⟩ := jetAt_uniform b (· ∈ Metric.closedBall y.1 (1/4))
    (fun _ => 1) (fun _ => 1) (fun _ => G) id (by
      intro p hp
      have hu : Ev (rad p ∈ Icc (1/2) 2) := by
        filter_upwards [hp] with i hi
        rw [Metric.mem_closedBall, dist_eq_norm] at hi
        have hl := (rad_le (p-y.1)).trans
          (mul_le_mul (show _ ≤ (2:ℝ) by rw [Real.sqrt_le_iff]; norm_num)
            hi (norm_nonneg _) (by norm_num))
        have hq := abs_le.mp ((abs_rad_sub_rad_le p y.1).trans hl)
        rw [rad_n] at hq
        constructor
        · rarith [hq.1]
        · rarith [hq.2]
      have ht : AllJetAt b 1 tor p := AllJetAt.of_compact hc
        (fun _ h => cd_tor (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1))) hu
      refine ((h (sph.toSph p)).comp_centered (f := fun p => (t, tor p))
        (x := p) ?_) 1
      simp only [Prod.mk_sub_mk, sub_self]
      exact AllJetAt.zero.prodMk (ht.sub (.const ht.val)))
  simp only [id, abs_one, mul_one] at hj
  have hsplit : Ev (dist x y ≤ 1/4 ∨ 1/4 < dist x y) :=
    by filter_upwards with i using le_or_gt ..
  rcases ev_or.mp hsplit with hd|hd
  · have hle : Ev (‖F (t, x.1) - F (t, y.1)‖ ≤ C * dist x y) := by
      filter_upwards [hd, hj] with i hi hj
      have h0 := (convex_closedBall y.1 (1/4)).norm_image_sub_le_of_norm_fderiv_le
        (fun p hp => (hj p hp).1.differentiableAt (by simp))
        (fun p hp => (fderiv_le_jnorm le_rfl).trans (hj p hp).2)
        (Metric.mem_closedBall_self (by norm_num)) (show x.1 ∈ _ from hi)
      simpa only [G, tor_n] using! h0
    price [hle, hC]
  · vprice [hd, (h x).val, (h y).val]

def drift (γ : ℝ → Dens) (p : ℝ × V 3) := γ p.1 (sph.toSph p.2)

lemma drift_n (γ : ℝ → Dens) (t : ℝ) (n : S2) : drift γ (t, n.1) = γ t n :=
  congrArg (γ t) (tos_n _)

def breeze (γ : ℝ → Dens) (t : ℝ) (n : S2) :=
  fderiv ℝ (drift γ) (t, n.1) (1, 0)

def Brief (γ : ℝ → Dens) (s : ℝ) : Prop :=
  ∀ t : ℝ, 100 < |t-s| → γ t = 0

section Window
variable [Request] [Design] [Scene]

/-- A window centered at `s`. -/
structure Window (γ : Hy (ℝ → Dens)) (s : Hy ℝ) : Prop where
  brief : Ev (Brief γ s)
  jets (t : Hy ℝ) (n : Hy S2) :
    AllJetAt puff 1 (drift γ) (t, n.1)

lemma drip_window {γ : Hy (ℝ → Dens)} (h : Drip γ) : Window γ 0 where
  jets := h.jets
  brief := by
    filter_upwards [h.supp] with i hi
    intro t ht
    exact hi t fun hm => ht.not_ge (by rw [sub_zero, abs_of_nonneg hm.1]; exact hm.2)

open Wave.WStable

lemma pulse_window (j : Hy ℕ) {ρ : Hy Dens} (h : Spray ρ) :
    Window (pulse j ρ) (date j) where
  brief := by
    filter_upwards with i
    intro t ht
    funext n
    rw [pulse, support_w (by rarith [ht, Real.pi_le_four]), zero_mul]
    rfl
  jets t n := by
    have hsplit : Ev (|t - date j| ≤ 100 ∨ 100 < |t - date j|) :=
      by filter_upwards with i using le_or_gt ..
    rcases ev_or.mp hsplit with ht|ht
    · let F : Hy (ℝ × V 3 → ℝ) := fun p => w p.1 * ρ (sph.toSph p.2)
      have hb : ‖(t - date j, n.1)‖ ≲[puff] 1 := by
        have hu : Ev (‖n.1‖ ≤ 1) :=
          by filter_upwards with i using (norm_le_rad _).trans (rad_n _).le
        vprice [hu, ht]
      have hq := AllJetAt.id hb
      have hf : AllJetAt puff 1 F (t - date j, n.1) :=
        mulJet (hq.fst.comp_left (.of_compact (isCompact_Icc (a := -100) (b := 100))
          (fun _ _ => smooth_w.contDiffAt)
          (by filter_upwards [ht] with i hi using abs_le.mp hi)))
          (hq.snd.comp_left (h.jets n))
      apply (AllJetAt.comp_add_left (-date j, 0) (hf.congr_point ?_)).congr
      · filter_upwards with i
        exact Eventually.of_forall fun p => by
          simp only [F, drift, pulse, Prod.fst_add, Prod.snd_add, zero_add, sub_eq_neg_add]
      · filter_upwards with i
        simp [sub_eq_neg_add]
    · apply AllJetAt.zero.congr
      filter_upwards [ht] with i hi
      filter_upwards [show ∀ᶠ p in 𝓝 (t, n.1), 100 < |p.1 - date j| from
        (continuousAt_fst.sub continuousAt_const).abs.eventually (lt_mem_nhds hi)] with p hp
      rw [drift, pulse, support_w (by rarith [hp, Real.pi_le_four]), zero_mul]

namespace Window

variable {γ : Hy (ℝ → Dens)} {s : Hy ℝ} (h : Window γ s)
include h

lemma regular : Ev (
    Continuous (Function.uncurry γ) ∧
    ∀ t n, HasDerivAt (γ · n) (breeze γ t n) t) := by
  have hd : Ev (∀ t (n : S2), DifferentiableAt ℝ (drift γ) (t, n.1)) := by
    rw [ev_forall]
    intro t
    rw [ev_forall]
    intro n
    filter_upwards [(h.jets t n 1).cd] with i hi using hi.differentiableAt (by simp)
  filter_upwards [hd] with i hi
  refine ⟨?_, fun t n => ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, n⟩
    have hc : ContinuousAt (fun x : ℝ × S2 => (x.1, x.2.1)) (t, n) :=
      continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd)
    have hl : ContinuousAt ((drift γ) ∘ fun x : ℝ × S2 => (x.1, x.2.1)) (t, n) :=
      ContinuousAt.comp (hi t n).continuousAt hc
    exact hl.congr (.of_forall (fun x => drift_n γ x.1 x.2))
  · exact ((hi t n).hasFDerivAt.comp_hasDerivAt (f := fun t => (t, n.1)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const ..))).congr_of_eventuallyEq
      (.of_forall (fun t => (drift_n γ t n).symm))

lemma bounds (t : Hy ℝ) (n : Hy S2) :
    γ t n ≲[puff] 1 ∧ breeze γ t n ≲[puff] 1 := by
  have hj := h.jets t n
  have hu := hj.val
  simp only [drift_n] at hu
  constructor
  · price [hu]
  · unfold breeze; vprice [hj.fderiv.val]

lemma lip (t : Hy ℝ) (n m : Hy S2) :
    γ t n - γ t m ≲[puff] dist n m ∧ breeze γ t n - breeze γ t m ≲[puff] dist n m := by
  have hu := jetLip (h.jets t) n m
  simp only [drift_n] at hu
  constructor
  · price [hu]
  · unfold breeze
    simp only [← _root_.sub_apply]
    vprice [jetLip (fun z => (h.jets t z).fderiv) n m]

end Window

end Window

/-! ## Turning on a short flight

The angular map at each time is a change of variables. Control it in C¹
directly from the C¹ estimate for flow error.
-/

def Wide (f : S2 → S2) : Prop :=
  ∀ n m, dist n m ≤ 2 * dist (f n) (f m)

lemma SpinC.turn_of_small (h : SpinC f) (hv : ∀ n, dist (f n) n ≤ 1/32)
    (hd : ∀ n : S2, ‖fderiv ℝ (spin f) n.1 - ContinuousLinearMap.id ℝ _‖ ≤ 1/2) :
    Turn f ∧ Wide f := by
  let g (x : V 3) := spin f x - x
  have value (x) : ‖g x‖ ≤ ‖x‖ / 16 := by
    have eq : g x = rad x • ((f (sph.toSph x)).1 - (sph.toSph x).1) := by
      rw [smul_sub, rad_tos]; rfl
    have h1 := hv (sph.toSph x)
    rw [Subtype.dist_eq, dist_eq_norm] at h1
    rw [eq, norm_smul, Real.norm_of_nonneg (rad_nonneg _)]
    have h2 := (rad_le x).trans (mul_le_mul_of_nonneg_right
      (show _ ≤ (2:ℝ) by rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))
    rarith [h2, h1 * rad_nonneg x]
  have lip (x y) : ‖g x - g y‖ ≤ (1/2) * ‖x - y‖ := by
    rcases lt_or_ge ‖x - y‖ ‖y‖ with hxy|hxy
    · have hs : x ∈ Metric.ball y ‖y‖ := by rwa [Metric.mem_ball, dist_eq_norm]
      have hn : ∀ p ∈ Metric.ball y ‖y‖, p ≠ 0 := by
        rintro _ hp rfl
        rw [Metric.mem_ball, dist_zero_left] at hp
        exact lt_irrefl _ hp
      exact (convex_ball y ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun p hp => ((h.diff (hn p hp)).hasFDerivAt.sub (hasFDerivAt_id _)).hasFDerivWithinAt)
        (fun p hp => h.fd_tos (hn p hp) ▸ hd (sph.toSph p))
        (Metric.mem_ball_self ((norm_nonneg _).trans_lt hxy)) hs
    · rarith [norm_sub_le (g x) (g y), value x, value y, hxy, norm_sub_norm_le x y, norm_nonneg y]
  have bound (x y) : dist x y ≤ 2 * dist (spin f x) (spin f y) := by
    have hl := lip x y
    unfold g at hl
    rw [sub_sub_sub_comm] at hl
    rw [dist_eq_norm, dist_eq_norm]
    rarith [(abs_le.mp (abs_norm_sub_norm_le (spin f x - spin f y) (x-y))).1, hl]
  refine ⟨⟨h, ?_, ?_⟩, ?_⟩
  · intro x y he
    have b := bound x y
    rw [he, dist_self, mul_zero] at b
    exact dist_eq_zero.mp (b.antisymm dist_nonneg)
  · intro z
    have hc : ContractingWith ⟨1/2, by norm_num⟩ (fun x => z - g x) :=
      ⟨by change (1:ℝ)/2 < 1; norm_num,
       lipschitzWith_iff_dist_le_mul.mpr fun x y => by
         rw [dist_sub_left, dist_eq_norm, dist_eq_norm]; exact lip x y⟩
    have he := hc.fixedPoint_isFixedPt
    exact ⟨_, (by
      rw [Function.IsFixedPt] at he
      change z - (_ - _) = _ at he
      rw [sub_sub_eq_add_sub, add_comm z, add_sub_assoc, add_eq_left] at he
      exact (sub_eq_zero.mp he).symm)⟩
  · intro n m
    have b := bound n.1 m.1
    rw [spin_n, spin_n] at b
    exact b

namespace Stream

def wind (P : Stream) (t : ℝ) (n : S2) :=
  deriv (P.e · n) t

structure Fluid (P : Stream) : Prop where
  e : Continuous (Function.uncurry P.e)
  u : Continuous (Function.uncurry P.u)
  vel (t : ℝ) (n : S2) : HasDerivAt (P.e · n) (P.wind t n) t
  cd (t : ℝ) : SpinC (P.u t)

lemma still_fluid : Fluid still where
  e := continuous_const
  u := continuous_snd
  vel _ _ := (differentiableAt_const _).hasDerivAt
  cd _ _ hp := (contDiffAt_rad hp).smul (cd_tor hp)

end Stream

def key (s t : ℝ) (n : S2) : Ray.Args :=
  (s, t, Ray.pack (launchPt n))

lemma keyed (g : Ray.Metric) (s t : ℝ) (n : S2) :
    (Ray.joint g .pos (key s t n)).2 = (northPt g s t n).2 := by
  unfold Ray.joint key
  rw [Ray.liftFlow_pack]
  rfl

lemma stream_fluid [Ray.FlowTheory] {g : Ray.Metric} (hg : Ray.Good g) (s : ℝ) :
    Stream.Fluid (stream g s) := by
  have hn (t n) : (northPt g s t n).2 ≠ 0 :=
    hg.flow_ne .pos s t (launchNe n)
  have hj (t n) : ContDiffAt ℝ 1 (Ray.joint g .pos) (key s t n) :=
    hg.cd_joint _ _ _ (Ray.pack_valid (launchNe n))
  have hk : Continuous (fun p : ℝ × S2 => key s p.1 p.2) :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have hc : Continuous (fun p : ℝ × S2 => (northPt g s p.1 p.2).2) := by
    simp only [← keyed]
    exact continuous_iff_continuousAt.mpr fun p =>
      ((hj p.1 p.2).continuousAt.comp
        (f := Function.uncurry (key s)) hk.continuousAt).snd
  refine ⟨continuous_rad.comp hc, continuous_iff_continuousAt.mpr
    (fun p => ContinuousAt.comp (f := fun q : ℝ × S2 => (northPt g s q.1 q.2).2) (x := p)
      (sph.continuousAt_toSph (hn _ _)) hc.continuousAt),
    fun t n => ?_, fun t p hp => ?_⟩
  · have hd : DifferentiableAt ℝ (fun v => (northPt g s v n).2) t :=
      (hg.flow_snd_deriv _ _ _ (launchNe n)).differentiableAt
    exact (DifferentiableAt.comp t
      ((contDiffAt_rad (k := 1) (hn t n)).differentiableAt one_ne_zero) hd).hasDerivAt
  · have hd : ContDiffAt ℝ 1 (fun q => (northPt g s t (sph.toSph q)).2) p := by
      simp only [← keyed]
      have ht : ContDiffAt ℝ 1 (fun q => key s t (sph.toSph q)) p :=
        contDiffAt_const.prodMk (contDiffAt_const.prodMk
          (contDiffAt_const.prodMk (cd_tor hp)))
      exact ((hj t _).comp p ht).snd
    exact (contDiffAt_rad hp).smul ((cd_tor (hn _ _)).comp
      (f := fun q => (northPt g s t (sph.toSph q)).2) p hd)

section
variable [Request] [Design] [Scene]

structure Calm (g : Hy Ray.Metric) : Prop where
  good : Ev (Ray.Good g)
  jets (s t : Hy ℝ) (n : Hy S2) (ht : Ev (|t-s| ≤ 200)) :
    JetAt puff 1 (√M) (Ray.joint g .pos - Ray.joint Ray.empty .pos) (key s t n)

lemma calm_dome [Sparse] [Yard] [YardOK] [DoubleTheory] [Ray.ShortTheory] :
    Calm Yard.dome where
  good := YardOK.ray_dome.good
  jets s t n ht := by
    obtain ⟨C, δ, _, hd, he⟩ := Ray.ShortTheory.quantitative 1 le_rfl 200 1 1 zero_lt_one
    obtain ⟨b, hb⟩ := YardOK.circ.small.bound 2
    obtain ⟨L, hL⟩ := DoubleTheory.bounds 2
    have hr : Ev (0 < L * (√M * d^(-b)) ∧ L * (√M * d^(-b)) < δ) := by price [hd, hL.pos]
    apply JetAt.of_bound (B := C * (L * (√M * d^(-b)))) (by price [])
    filter_upwards [ht, YardOK.setup, YardOK.ray_dome.good, hb, hr] with i ht hy hg hb hr
    have h := (he _ hg hg.regular _ hr.1 hr.2
      (hL.small le_rfl hy.circ.evenDisk (fun x _ => hb x))).flow_err .pos
    have hn : key s t n ∈ Ray.legs 200 1 1 := ⟨ht, Ray.band_pack (rad_n _)⟩
    exact ⟨h.cd hn, h.jet hn⟩

variable [Ray.FlowTheory] {g : Hy Ray.Metric} {s t : Hy ℝ}

namespace Calm
variable (h : Calm g)
include h

lemma jet_momentum {x : Hy E} {τ : Hy (E → ℝ)} {n : Hy (E → S2)}
    (ht : JetAt puff 1 1 (fun y => τ y - τ x) x)
    (hn : JetAt puff 1 1 (fun y => (n y).1) x)
    (hs : Ev (|τ x - s| ≤ 200)) :
    JetAt puff 1 (√M) (fun y => (northPt g s (τ y) (n y)).2 - (n y).1) x := by
  have hj : JetAt puff 1 1 (fun y => key s (τ y) (n y) - key s (τ x) (n x)) x := by
    simp only [key, Ray.pack, launchPt, Prod.mk_sub_mk, sub_self]
    exact .prodMk .zero (ht.prodMk (.prodMk .zero (hn.sub (.const hn.val))))
  apply (((h.jets s (τ x) (n x) hs).comp_centered
    (f := fun y => key s (τ y) (n y)) hj (.const _)).snd).congr
  filter_upwards with i
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.sub_apply, Prod.snd_sub, keyed]
  rw [show (northPt Ray.empty s (τ y) (n y)).2 = (n y).1 from
    congrArg Prod.snd (Ray.flow_empty .pos _ _ (launchNe _))]

lemma through {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {F : V 3 → D} (hc : ∀ p, p ≠ 0 → ContDiffAt ℝ 2 F p)
    {x : Hy E} {τ : Hy (E → ℝ)} {n : Hy (E → S2)}
    (ht : JetAt puff 1 1 (fun y => τ y - τ x) x)
    (hn : JetAt puff 1 1 (fun y => (n y).1) x)
    (hs : Ev (|τ x - s| ≤ 200)) :
    JetAt puff 1 (√M) (fun y => F (northPt g s (τ y) (n y)).2 - F (n y).1) x := by
  have he := h.jet_momentum ht hn hs
  have hj := (he.mono (B := 1) (by price [])).add hn
  simp only [sub_add_cancel] at hj
  obtain ⟨a, ha⟩ := exists_near_of_compactSpace (n x)
  have hb := ha.map_nhds continuous_subtype_val.continuousAt
  refine JetAt.comp_sub_of_near (k := 1) he hj hn (hc _ (ne_n a)) (hb.trans_dist ?_) hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : Ev (‖(northPt g s (τ x) (n x)).2 - (n x).1‖ < ε) := by price [he.val, hε]
  filter_upwards [hε'] with i hi
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  exact hi

variable (ht : Ev (|t-s| ≤ 200))
include ht

lemma jet_spin (n : Hy S2) :
    JetAt puff 1 (√M) (fun p => spin ((stream g s).u t) p - p) n.1 := by
  have hr : JetAt puff 1 1 rad n.1 := sphereJet n (fun _ => contDiffAt_rad) 1
  have hu := h.through (F := tor) (fun _ => cd_tor)
    (τ := fun _ => t) (n := sph.toSph)
    (by simp only [sub_self]; exact .zero) (torJet n 1) ht
  have hp := hr.smul hu (.const _)
  simp only [one_mul, tor_n, smul_sub, rad_tos] at hp
  exact hp

lemma dir (n : Hy S2) : dist ((stream g s).u t n) n ≲[puff] √M := by
  have hv := (h.jet_spin ht n).val
  simp only [spin_n] at hv
  exact hv

lemma jet_wind (n : Hy S2) :
    JetAt puff 1 (√M) (fun v => (stream g s).e v n - 1) t := by
  have hn : JetAt puff 1 1 (fun _ => n.1) t :=
    .const (by price [show Ev (‖n.1‖ ≤ 1) from .of_forall ((norm_le_rad _).trans (rad_n _).le)])
  have hj : JetAt puff 1 1 (fun v => v - t) t := by
    simp only [sub_eq_neg_add]
    exact JetAt.comp_add_left (-t) (f := fun v => v) (.id (by price []))
  have hu := h.through (F := rad) (fun _ => contDiffAt_rad)
    (τ := fun v => v) (n := fun _ => n) hj hn ht
  simp only [rad_n] at hu
  exact hu

lemma energy (n : Hy S2) : (stream g s).e t n - 1 ≲[puff] √M := by
  price [(h.jet_wind ht n).val]

lemma wind (n : Hy S2) : (stream g s).wind t n ≲[puff] √M := by
  have hp := (JetAt.fderiv (k := 0) (h.jet_wind ht n)).val
  have hd : Ev ((stream g s).wind t n =
      fderiv ℝ (fun v => (stream g s).e v n - 1) t 1) := by
    filter_upwards with i
    exact (deriv_sub_const (f := fun v => (stream g s).e v n) (x:=t) 1).symm
  vprice [hd, hp]

lemma fd (n : Hy S2) :
    ‖fderiv ℝ (spin ((stream g s).u t)) n.1 - ContinuousLinearMap.id ℝ _‖ ≲[puff] √M := by
  have hp := (JetAt.fderiv (k := 0) (h.jet_spin ht n)).val
  have hd : Ev (‖fderiv ℝ (spin ((stream g s).u t)) n.1 - ContinuousLinearMap.id ℝ _‖ =
      ‖fderiv ℝ (fun p => spin ((stream g s).u t) p - p) n.1‖) := by
    filter_upwards [h.good] with i hi
    exact congrArg norm ((((stream_fluid hi s).cd t).diff
      (ne_n n)).hasFDerivAt.sub (hasFDerivAt_id _)).fderiv.symm
  price [hp, hd]

omit [Request] [Design] [Scene] [Ray.FlowTheory] h ht in
private lemma cd : ContDiff ℝ 1 (fun L : V 3 →L[ℝ] V 3 => L.det) := by
  let Mx : (V 3 →L[ℝ] V 3) →ₗ[ℝ] Mat 3 3 :=
    { toFun := fun L => LinearMap.toMatrix' L.toLinearMap
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _ }

  rw [show (fun L : V 3 →L[ℝ] V 3 => L.det) = Matrix.det ∘ Mx.toContinuousLinearMap
    from funext fun _ => (LinearMap.det_toMatrix' _).symm]
  exact contDiff_det.comp Mx.toContinuousLinearMap.contDiff

lemma fee_cost (n : Hy S2) : fee ((stream g s).u t) n - 1 ≲[puff] √M := by
  let i := ContinuousLinearMap.id ℝ (V 3)
  obtain ⟨K, W, hW, hK⟩ := (cd.contDiffAt (x := i)).exists_lipschitzOnWith
  let L : Hy (V 3 →L[ℝ] V 3) := fderiv ℝ (spin ((stream g s).u t)) n.1
  have hf : ‖L - i‖ ≲[puff] √M := h.fd ht n
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hW
  have he : Ev (‖L - i‖ < r) := by price [hf, hr]
  have he' : Ev (|fee ((stream g s).u t) n - 1| ≤ K * ‖L - i‖) := by
    filter_upwards [he] with k hk
    have he := hK.dist_le_mul L (hb (by rwa [Metric.mem_ball, dist_eq_norm]))
      i (mem_of_mem_nhds hW)
    rw [show i.det = 1 from LinearMap.det_id] at he
    simpa only [abs_one, dist_eq_norm] using! (abs_abs_sub_abs_le_abs_sub L.det 1).trans he
  price [he', hf]

lemma turn :
    Ev (Turn ((stream g s).u t) ∧ Wide ((stream g s).u t)) := by
  have hv : Ev (∀ n, dist ((stream g s).u t n) n ≤ 1/32) := by
    rw [ev_forall]; intro n; price [h.dir ht n]
  have hd : Ev (∀ n : S2, ‖fderiv ℝ (spin ((stream g s).u t)) n.1 -
      ContinuousLinearMap.id ℝ _‖ ≤ 1/2) := by
    rw [ev_forall]; intro n; price [h.fd ht n]
  filter_upwards [h.good, hv, hd] with k hk hv hd using
    ((stream_fluid hk s).cd t).turn_of_small hv hd

end Calm
end

/-! ## Integration rules -/

def watch (s : ℝ) := Set.Icc (s-200) (s+200)

lemma mem_watch {s t : ℝ} : t ∈ watch s ↔ |t-s| ≤ 200 := by
  rw [watch, mem_Icc, abs_le]; constructor <;> rintro ⟨h, k⟩ <;> constructor <;> rarith [h, k]

namespace Cloud

def recv (a : Cloud) (F : ℝ → S2 → E) (t : ℝ) (n : S2) :=
  a.wt t n • F t (a.u t n)

structure Clean (a : Cloud) (s : ℝ) : Prop where
  brief : Brief a.γ s
  fluid : Stream.Fluid a.toStream
  cont : Continuous (Function.uncurry a.γ)
  vel (t : ℝ) (n : S2) : HasDerivAt (a.γ · n) (breeze a.γ t n) t

namespace Clean
variable {a : Cloud} {s : ℝ} (h : a.Clean s)
include h

lemma wt : Continuous (Function.uncurry a.wt) :=
  h.cont.mul h.fluid.e

lemma wt_vanish {t : ℝ} (ht : 100 < |t-s|) (n : S2) : a.wt t n = 0 := by
  simp only [Cloud.wt, h.brief _ ht, Pi.zero_apply, zero_mul]

lemma vanish {t : ℝ} (ht : t ∉ watch s) (n : S2) : a.wt t n = 0 := by
  rw [mem_watch, not_le] at ht
  exact h.wt_vanish (by rarith [ht]) n

lemma recv_vanish {t : ℝ} (ht : t ∉ watch s) (n : S2) (F : ℝ → S2 → E) :
    a.recv F t n = 0 := by rw [recv, h.vanish ht, zero_smul]

variable {F G : ℝ → S2 → E} (hf : Continuous (Function.uncurry F))
include hf

lemma recv : Continuous (Function.uncurry (a.recv F)) :=
  h.wt.smul (hf.comp (continuous_fst.prodMk h.fluid.u))

lemma integ : Integrable (Function.uncurry (a.recv F)) (volume.prod area2) := by
  apply (h.recv hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K := watch s ×ˢ univ)
    (isCompact_Icc.prod isCompact_univ)
  exact fun x hx => h.recv_vanish (fun ht => hx ⟨ht, trivial⟩) x.2 F

lemma prod : a.avg F = ∫ x, a.recv F x.1 x.2 ∂(volume.prod area2) :=
  (integral_prod_symm _ (h.integ hf)).symm

lemma time : a.avg F = ∫ t, ∫ n, a.recv F t n ∂area2 := by
  rw [h.prod hf]
  exact integral_prod _ (h.integ hf)

lemma add (hg : Continuous (Function.uncurry G)) :
    a.avg (fun t n => F t n + G t n) = a.avg F + a.avg G := by
  have hj : Continuous (Function.uncurry (fun t n => F t n + G t n)) := hf.add hg
  rw [h.prod hj, h.prod hf, h.prod hg]
  simpa only [Cloud.recv, smul_add] using!
    integral_add (h.integ hf) (h.integ hg)

lemma clm [CompleteSpace E] {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] (L : E →L[ℝ] D) :
    L (a.avg F) = a.avg (fun t n => L (F t n)) := by
  have hg : Continuous (Function.uncurry (fun t n => L (F t n))) := L.continuous.comp hf
  rw [h.prod hf, h.prod hg]
  simpa only [Function.uncurry, Cloud.recv, map_smul] using
    (L.integral_comp_comm (h.integ hf)).symm

lemma passage {b : Cloud} {f : S2 → S2} (hb : Passage a b f) :
    a.avg F = b.avg F := by
  have hm : StronglyMeasurable (fun n => ∫ t, a.recv F t n) :=
    (h.recv hf).stronglyMeasurable.integral_prod_left
  change (∫ n, (∫ t, a.recv F t n) ∂area2) = _
  rw [hb.turn.integral hm]
  unfold avg
  simp only [Cloud.recv, ← integral_smul, smul_smul, hb.u, hb.wt]

omit hf in
lemma sum {ι : Type} (s' : Finset ι) (f : ι → ℝ → S2 → E)
    (hf : ∀ i ∈ s', Continuous (Function.uncurry (f i))) :
    a.avg (fun t n => ∑ i ∈ s', f i t n) = ∑ i ∈ s', a.avg (f i) := by
  have hg : Continuous (Function.uncurry (fun t n => ∑ i ∈ s', f i t n)) :=
    continuous_finsetSum _ hf
  rw [h.prod hg]
  conv_lhs => simp only [Cloud.recv, Finset.smul_sum]
  exact (integral_finsetSum _ (fun i hi => h.integ (hf i hi))).trans
    (Finset.sum_congr rfl fun i hi => (h.prod (hf i hi)).symm)

end Clean
end Cloud

def Cloud.wt' (a : Cloud) (t : ℝ) (n : S2) :=
  breeze a.γ t n * a.e t n + a.γ t n * a.wind t n

lemma Cloud.Clean.hasDeriv {a : Cloud} {s} (h : a.Clean s) (t : ℝ) (n : S2) :
    HasDerivAt (a.wt · n) (a.wt' t n) t :=
  (h.vel t n).mul (h.fluid.vel t n)

def dry (γ : ℝ → Dens) : Cloud := ⟨.still, γ⟩

lemma dry_wt (γ : ℝ → Dens) (t n) : (dry γ).wt t n = γ t n :=
  mul_one _

lemma dry_wt' (γ : ℝ → Dens) (t n) : (dry γ).wt' t n = breeze γ t n := by
  simp [dry, Cloud.wt', Stream.wind, Stream.still]

section
variable [Request] [Design] [Scene]

def wet [Yard] [UIdx] (s : ℝ) (γ : ℝ → Dens) : Cloud := ⟨stream Yard.dome s, γ⟩

namespace Window
variable {γ : Hy (ℝ → Dens)} {s : Hy ℝ} (h : Window γ s)
include h

lemma clear : Ev ((dry γ).Clean s) := by
  filter_upwards [h.brief, h.regular] with k hk hh using
    ⟨hk, Stream.still_fluid, hh.1, hh.2⟩

lemma dry_bounds (t : Hy ℝ) (n : Hy S2) :
    (dry γ).wt t n ≲[puff] 1 ∧ (dry γ).wt' t n ≲[puff] 1 := by
  simp only [dry_wt, dry_wt']
  exact h.bounds _ _

variable [Yard] [Ray.FlowTheory] (c : Calm Yard.dome) {t : Hy ℝ}
include c

lemma fresh_at (v : Hy ℝ) : Ev ((wet v γ).Clean s) := by
  filter_upwards [h.brief, h.regular, c.good] with k hk hh g using
    ⟨hk, stream_fluid g _, hh.1, hh.2⟩

lemma fresh : Ev ((wet s γ).Clean s) := h.fresh_at c s

lemma wet_bounds (ht : Ev (|t-s| ≤ 200)) (n : Hy S2) :
    (wet s γ).wt t n ≲[puff] 1 ∧ (wet s γ).wt' t n ≲[puff] 1 := by
  simp only [Cloud.wt, Cloud.wt', wet]
  price [h.bounds t n, c.energy ht n, c.wind ht n]

lemma delta (ht : Ev (|t-s| ≤ 200)) (n : Hy S2) :
    (wet s γ).wt t n - (dry γ).wt t ((wet s γ).u t n) ≲[puff] √M ∧
    (wet s γ).wt' t n - (dry γ).wt' t ((wet s γ).u t n) ≲[puff] √M := by
  simp only [dry_wt, dry_wt', wet]
  simp only [Cloud.wt, Cloud.wt']
  have e1 (x y z : ℝ) : x * y - z = x * (y-1) - (z-x) := by ring
  have e2 (x y u z : ℝ) : x * y + u - z = x * (y-1) + u - (z-x) := by ring
  constructor
  · conv_lhs => intro; rw [e1]
    price [h.bounds t n, h.lip t ((stream Yard.dome s).u t n) n,
      c.dir ht n, c.energy ht n]
  conv_lhs => intro; rw [e2]
  price [h.bounds t n, h.lip t ((stream Yard.dome s).u t n) n,
    c.dir ht n, c.energy ht n, c.wind ht n]

end Window
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Snow
