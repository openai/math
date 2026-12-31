module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabLoc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftPuff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileRod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conormal estimates for retarded primitives

Part of tube continuation (ADS, `atube`). A profile concentrated on
one sheet can be fed through a retarded primitive. The result is a
profile, one degree shallower, plus a smooth remainder (`KernelRodAPI`).
The key step is the fixed-scale estimate in Short.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open scoped FilterAll RealArith

open MeasureTheory Filter Topology
open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

/-!
## Layers: Layer bounds

A convenient way to absorb logarithmic losses from integration at a
critical exponent. For the action of wavelets on sheet profiles in
tube continuation (ADS, `atube`).
-/

namespace RodKernel
open Set

variable [Setup] {X E : Type} [MeasurableSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {K : Hy (Set X)} {f : Hy (X → E)} {A : Hy ℝ}

lemma mass_est {B : Hy ℝ} (hk : Ev (μ K < ⊤)) (hv : μ.real K ≲[loss] B)
    (h : ∀ x : Hy X, Ev (x ∈ K) → ‖f x‖ ≲[loss] A) :
    ‖∫ x in K, f x ∂μ‖ ≲[loss] A * B := by
  obtain ⟨C,hC,-,he⟩ := loss.uniform (· ∈ K) (fun x => ‖f x‖) (fun _ => A) h
  refine .trans (loss.of_at hC ?_) ((.refl A : A ≲[loss] A).mul hv)
  filter_upwards [he,hk] with _ he hk
  rw [abs_of_nonneg (norm_nonneg _),abs_mul,abs_of_nonneg measureReal_nonneg, ← mul_assoc]
  exact norm_setIntegral_le_of_norm_le_const hk (fun x hx => (le_abs_self _).trans (he x hx))

omit [Nonempty X] in
lemma split_est {S : Hy (Set X)} (hK : Ev (MeasurableSet K)) (hS : Ev (MeasurableSet S))
    (hl : ‖∫ x in K ∩ S, f x ∂μ‖ ≲[loss] A)
    (hr : ‖∫ x in K \ S, f x ∂μ‖ ≲[loss] A) :
    ‖∫ x in K, f x ∂μ‖ ≲[loss] A := by
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hl.add hr)
  filter_upwards [hK,hS] with _ hK hS
  by_cases hi : IntegrableOn f K μ
  · have e := setIntegral_sdiff (hK.inter hS) hi inter_subset_left
    rw [show K \ (K ∩ S) = K \ S by ext; simp] at e
    rw [eq_add_of_sub_eq' e.symm]
    exact norm_add_le ..
  · rw [integral_undef hi,norm_zero]
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Outside an exceptional set of measure about w^c, the integrand
costs at most w^(-c), with a bottom scale w². -/
def Layers (μ : Measure X) (K : Hy (Set X)) (P : ℝ → Hy X → Prop) :=
  ∀ c : ℝ, 0 < c → ∃ S : Hy (Set X), Ev (MeasurableSet S) ∧
    μ.real (K ∩ S) ≲[loss] w^c ∧
    ∀ x : Hy X, Ev (x ∈ K) → (Ev (x ∉ S) ∨ 2 ≤ c) → P c x

lemma layers_est (hK : Ev (MeasurableSet K)) (hk : Ev (μ K < ⊤))
    (hv : μ.real K ≲[loss] 1)
    (h : Layers μ K fun c x => ‖f x‖ ≲[loss] A * w ^ (-c)) :
    ‖∫ x in K, f x ∂μ‖ ≲[loss] A := by
  refine loss_limit fun d hd => ?_
  suffices g : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → 2 ≤ p + n*(-d) →
      ∀ T : Hy (Set X), Ev (MeasurableSet T) → Ev (T ⊆ K) →
      μ.real T ≲[loss] w ^ p → ‖∫ x in T, f x ∂μ‖ ≲[loss] A * w^d by
    obtain ⟨n,hn⟩ := exists_nat_gt (2/(-d))
    exact g n 0 le_rfl (by rw [zero_add]; exact ((div_lt_iff₀ (neg_pos.mpr hd)).mp hn).le)
      K hK (.of_forall (fun {_} {_} => id)) (by simpa using hv)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hn T hT hs ht
    obtain ⟨S,hS,hm,he⟩ := h (p-d) (sub_pos.mpr (hd.trans_le hp))
    have good (U : Hy (Set X)) (hu : Ev (U ⊆ T)) (hx : Ev (∀ x ∈ U, x ∉ S) ∨ 2 ≤ p-d) :
        ‖∫ x in U, f x ∂μ‖ ≲[loss] A*w^d := by
      have ht' : Ev (μ T < ⊤) := filter_all _ => (measure_mono ¡hs).trans_lt ¡hk
      have vu : μ.real U ≲[loss] w ^ p :=
        .trans (.of_le (.of_forall measureReal_nonneg)
          (filter_all _ => measureReal_mono ¡hu (¡ht').ne)) ht
      have b := mass_est (f := f)
        (filter_all _ => (measure_mono ¡hu).trans_lt ¡ht') vu
        (fun x hx' => he x (filter_all _ => (¡hs) ((¡hu) ¡hx')) (hx.imp_left fun hi =>
          filter_all _ => (¡hi) _ ¡hx'))
      simpa only [mul_assoc, ← wp_add, show -(p-d)+p=d by rarith] using b
    cases n with
    | zero => exact good T (.of_forall (fun {_} {_} => id)) (.inr (by push_cast at hn; rarith [hn,hd]))
    | succ n =>
      refine split_est hT hS (ih n (by omega) (p-d) (by rarith [hp,hd])
        (by push_cast at hn; rarith [hn]) _ (filter_all _ => (¡hT).inter ¡hS)
        (filter_all _ => inter_subset_left.trans ¡hs) ?_)
        (good _ (.of_forall (fun {_} {_} h => h.1)) (.inl (.of_forall (fun _ h => h.2))))
      exact .trans (.of_le (.of_forall measureReal_nonneg)
        (filter_all _ => measureReal_mono (inter_subset_inter_left _ ¡hs)
          ((measure_mono inter_subset_left).trans_lt ¡hk).ne)) hm

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [OpensMeasurableSpace X]

omit [Nonempty X] in
lemma layers_tilt [IsFiniteMeasureOnCompacts μ]
    {g : Hy (V 4 → X → E)} {z R : Hy (V 4)}
    (hK : Ev (IsCompact K)) (hv : μ.real K ≲[loss] 1) (hr : Ev (∀ i, R i ≠ 0))
    (hc : Ev (∀ x ∈ K, ContDiffAt ℝ ∞ (Function.uncurry g) (z,x)))
    (h : Layers μ K fun c x =>
      TiltAt loss (A * w ^ (-c)) R (fun t => g t x) z) :
    TiltAt loss A R (fun t => ∫ x in K, g t x ∂μ) z := by
  refine ⟨hr, fun k => ?_, fun l => ?_⟩
  · filter_upwards [hK,hc] with _ hK hc
    exact contDiffAt_infty.mp (contDiffAt_setIntegral_compact hK hc (by simp)) _
  refine .trans (.of_abs_le ?_) (layers_est (f := fun x => pds l (fun t => g t x) z)
    (hK.mono fun h => h.measurableSet) (hK.mono fun h => h.measure_lt_top) hv ?_)
  · filter_upwards [hK,hc] with _ hK hc
    rw [pds_setIntegral_compact hK l (fun x hx => contDiffAt_infty.mp (hc x hx) _)]
  · intro c hc
    obtain ⟨S,hS,hm,he⟩ := h c hc
    exact ⟨S,hS,hm,fun x hx hgood => by
      simpa only [mul_right_comm] using (he x hx hgood).bound l⟩

/-! ### The two-codimensional case -/

omit [Setup] in
lemma qp : 0 < q := by norm_num [q]

lemma wpneg [UIdx] (c : ℝ) : w ^ (-c) = (w^c)⁻¹ := Real.rpow_neg wpos.le c

lemma wp1 [UIdx] {c : ℝ} (hc : 0 ≤ c) : w^c ≤ 1 := by
  simpa only [Real.rpow_zero] using wple hc

lemma two_dim [UIdx] {c t : ℝ} {z : V 4} {k : ℕ} (hk : k ≤ 2)
    (hc : 0 < c) (ht : 0 < t) (ht' : t ≤ w^q)
    (h : t * w^(c/2) ≤ ‖transverse z‖ ∨ 2 ≤ c) :
    rate q z ^ k ≤ t⁻¹ ^ k * w ^ (-c) := by
  have bg : t * w^(c/2) ≤ girth z := by
    rcases h with h|h
    · exact le_add_of_nonneg_of_le wpos.le h
    refine (mul_le_of_le_one_left (wppos _).le (ht'.trans (wp1 qp.le))).trans ?_
    exact (wple (show 1 ≤ c/2 by rarith [h])).trans (by simpa using girth_ge z)
  have br : rate q z ≤ (t * w^(c/2))⁻¹ := by
    have hp := mul_pos ht (wppos (c/2))
    refine max_le ?_ (inv_anti₀ hp bg)
    rw [wpneg]
    exact inv_anti₀ hp ((mul_le_of_le_one_right ht.le (wp1 (by rarith [hc]))).trans ht')
  rw [mul_inv, ← wpneg] at br
  refine (pow_le_pow_left₀ (rate_pos q z).le br k).trans ?_
  rw [mul_pow, ← wp_j]
  exact mul_le_mul_of_nonneg_left (wple (by
    have : (k:ℝ) ≤ 2 := by exact_mod_cast hk
    rarith [hc * this])) (by positivity)

end RodKernel

/-!
## Tail: Large scales on sheet profiles

Part of tube continuation (ADS, `atube`). The long-range part of a
retarded primitive (scales from L to reach) is a smooth term at
frequency 1/L, even on a profile of depth two. By the hit-volume
bound we pick up at most the logarithmic loss from integrating the
depth-two profile in the two transverse dimensions.
-/

namespace RodKernel
open Set

variable [Setup] [Pick] [Ready] {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {α : ℝ} {e s : Bool} {j : ℕ} {v : ℝ} {f : HF E}

lemma off_axis (hf : Rod q s j v f) (hq : Ev (Quiet f)) (hj : j ≤ 2)
    (hα : q ≤ α) {x : Hy (V 4)} {c : ℝ} (hc : 0 < c)
    (hx : Ev (x 0 ≤ topTime))
    (h : Ev (x ∉ slab ∩ tube s (w^α*w^(c/2))) ∨ 2 ≤ c) :
    ‖trim f x‖ ≲[loss] w^v * ((w^α)⁻¹^j * w^(-c)) := by
  by_cases hz : Ev (trim f x = 0)
  · exact .of_abs_le (hz.mono fun hi => by rw [hi,norm_zero,abs_zero]; exact abs_nonneg _)
  have hx' : Ev (x ∈ slab) :=
    filter_all _ => ⟨le_of_not_ge (fun he => (¡(ev_not.mpr hz)) (trim_le he)),¡hx⟩
  have eq : Ev (trim f x = f x) := filter_all _ => (¡hq).trim_ge (¡hx').1
  have hr : Ev (x ∈ tube s r) := by
    filter_upwards [loaded,hf.supp,eq,ev_not.mpr hz] with _ l hs eq hz
    refine l.closure_tube (half_lt_self Setup.r_pos) ?_
    exact not_not.mp (fun hm => hz (eq.trans (hs _ hm)))
  have ray := RayPt.of_back hx' hr
  refine .trans (.of_abs_le (eq.mono fun hi => ?_)) ((hf.read ray).trans
    ((Budget.Bound.refl (w^v)).mul (.of_le
      (.of_forall (pow_nonneg (rate_pos _ _).le _)) ?_)))
  · rw [hi]
  rcases h with h|h
  · filter_upwards [ray.onRay,h,hx'] with _ hx h hx'
    apply two_dim hj hc (wppos _) (wple hα)
    left
    exact le_of_not_gt fun hm => h ⟨hx', _,hm,hx.2⟩
  · exact .of_forall (two_dim hj hc (wppos _) (wple hα) (.inr h))

lemma hit_layer (hα : q ≤ α) {t : Hy ℝ} (ht : Ev (t ∈ Icc (w^α) reach))
    (x : Hy (V 4)) (s : Bool) {c : ℝ} (hc : 0 < c) :
    let S : Zone := Hit.hits s x (-t) (w^α*w^(c/2))
    Ev (MeasurableSet S) ∧ volume.real (drum ∩ S) ≲[loss] w^c := by
  have ha : Ev (w^α*w^(c/2) ≤ r/2) := by
    filter_upwards [wp_lt (qp.trans_le hα) (half_pos Setup.r_pos)] with _ h
    exact (mul_le_of_le_one_right (wppos _).le (wp1 (by rarith [hc]))).trans h.le
  constructor
  · filter_upwards [loaded,ha] with _ l ha
    exact (meas_slab.inter (l.open_tube s
      (ha.trans (half_le_self Setup.r_pos.le))).measurableSet).preimage
      (by fun_prop)
  obtain ⟨C,hC,b⟩ := Hit.sights s
  apply loss.of_bound
  refine le_bound (c := C) (.of_forall measureReal_nonneg) ?_
  filter_upwards [ha,b,ht] with _ ha b ht
  have hp := (wppos _).trans_le ht.1
  have h : |-t| = t := (abs_neg _).trans (abs_of_pos hp)
  have he := b.drum hC (mul_nonneg (wppos _).le (wppos _).le) ha
    (neg_ne_zero.mpr hp.ne') (h.trans_le (ht.2.trans (by norm_num [reach]))) x
  rw [inter_comm]
  rw [h] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hq : w^α*w^(c/2)/t ≤ w^(c/2) := by
    rw [div_le_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_left ht.1 (wppos _).le
  rw [sq]
  exact (mul_self_le_mul_self
    (div_nonneg (mul_nonneg (wppos _).le (wppos _).le) hp.le) hq).trans
    (by rw [← wp_add,add_halves])

omit [Ready] [Pick] [FiniteDimensional ℝ F] in
lemma density_bound (W : Wavelet E F) {u : Hy (V 4)} (hu : Ev (u ∈ drum)) (x : Hy E) :
    ‖W.density u x‖ ≲[loss] ‖x‖ := by
  obtain ⟨C,hC⟩ := compact_drum.exists_bound_of_continuousOn W.cd.continuous.continuousOn
  exact loss.of_bound (le_bound (.of_forall (norm_nonneg _)) (hu.mono fun hi =>
    ((W.density _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC _ hi) (norm_nonneg _))))

omit [FiniteDimensional ℝ F] in
lemma far (W : Wavelet E F) (hf : Rod q s j v f) (hq : Ev (Quiet f)) (hj : j ≤ 2)
    (hα : q ≤ α) {x : Hy (V 4)} (hx : Ev (x ∈ slab))
    {t : Hy ℝ} (ht : Ev (t ∈ Icc (w^α) reach)) :
    ‖W.skim t f x‖ ≲[loss] w^v * (w^α)⁻¹^j := by
  simp only [Wavelet.skim,Wavelet.scale,sub_eq_add_neg, ← neg_smul]
  refine layers_est (.of_forall compact_drum.measurableSet)
    (.of_forall compact_drum.measure_lt_top) (.const _) ?_
  intro c hc
  have h := hit_layer hα ht x s hc
  refine ⟨_,h.1,h.2,fun u hu hg => ?_⟩
  simp only [mul_assoc]
  refine (density_bound W hu _).trans (off_axis hf hq hj hα hc ?_ hg)
  filter_upwards [hu,hx,ht] with _ hu hx ht
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ((wppos _).le.trans ht.1))
      (le_trans (by norm_num) (drum_time hu).1))).trans hx.2

omit [FiniteDimensional ℝ F] in
lemma far_pd (W : Wavelet E F) (hf : Rod q s j v f) (hq : Ev (Quiet f)) (hj : j ≤ 2)
    (hα : q ≤ α) {x : Hy (V 4)} (hx : Ev (x ∈ slab))
    {t : Hy ℝ} (ht : Ev (t ∈ Icc (w^α) reach)) (l : Word) :
    Size (v - 5*α - α*l.length) (W.skim t (pds l f) x) := by
  have hs : ‖W.skim t (pds l f) x‖ ≲[loss]
      w^v * (w^α)⁻¹^j * (w^α)⁻¹^l.length := by
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_)
      ((far (W.diffs l) hf hq hj hα hx ht).mul (.refl _))
    filter_upwards [hq,ht] with _ hq ht
    rw [← W.skim_diffs hq t l,Pi.smul_apply,norm_smul,
      Real.norm_of_nonneg (pow_nonneg ((wppos _).le.trans ht.1) _),inv_pow,
      ← div_eq_mul_inv,le_div_iff₀ (pow_pos (wppos _) _),mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (wppos _).le ht.1 _) (norm_nonneg _)
  simp only [← wpneg, ← wp_j, ← wp_add] at hs
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  exact hs.trans (wp_bound (by rarith [(qp.trans_le hα) * hj',qp.trans_le hα]))

lemma tail (W : Wavelet E F) (hf : Rod q s j v f) (hq : Ev (Quiet f)) (hj : j ≤ 2)
    (hα : q ≤ α) : Spot slab α (v-5*α) (W.send f - W.run (w^α) f) := by
  let m : Hy Mode := .range (w^α)
  refine ⟨hf.fine.mono (fun hi => (W.fine_send hi).sub (W.fine_act m hi)), fun l x hx => ?_⟩
  have vol : volume.real (Icc (w^α) reach) ≲[loss] 1 :=
    .trans (.of_le (.of_forall measureReal_nonneg) (.of_forall (measureReal_mono
      (Icc_subset_Icc (wppos _).le le_rfl) isCompact_Icc.measure_lt_top.ne))) (.const _)
  have b := mass_est (.of_forall isCompact_Icc.measure_lt_top) vol
    (f := fun t => W.skim t (pds l f) x)
    (fun t ht => (far_pd W hf hq hj hα hx ht l).bound)
  simp only [mul_one] at b
  refine Budget.Bound.trans (.of_abs_le ?_) b
  filter_upwards [hq,wp_lt (qp.trans_le hα) reach_pos] with _ hq hw
  have e := W.tail_integral (wppos _).le hw.le (hq.toFine.pds l)
  change W.send _ - W.act m _ = _ at e
  rw [W.send_pds hq,W.act_pds _ hq] at e
  change |‖pds l (W.send f - W.act m f) x‖| ≤ _
  rw [pds_sub _ _, ← Pi.sub_apply,e]
  · exact contDiffAt_infty.mp (W.fine_send hq.toFine).cd.contDiffAt _
  · exact contDiffAt_infty.mp (W.fine_act m hq.toFine).cd.contDiffAt _

end RodKernel

/-!
## Shift: Moving source coordinates

Part of tube continuation (ADS, `atube`). A local formula for a
wavelet on a sheet chart.

Fix a short scale t > 0 and a target z in the interior of the chart,
physical point chart z. For a nearby target u, write the wavelet
integral in terms of the source chart coordinate

    motion(u) − t y

where y ranges over a fixed compact window. We can choose the motion:
follow the target, or follow it only in tangential coordinates. By
the quantitative local inverses of the chart this covers the required
velocities, even at the top of the slab (the source time is earlier).
-/

namespace RodKernel
open scoped DecArith
open Set Metric
open scoped NNReal

/-- The center in the source parametrization. With `freeze`, it doesn't
follow the target in the transverse coordinates. -/
def motion (freeze : Bool) (z u : V 4) : V 4 :=
  fun i => if freeze = false ∨ i < 2 then u i else z i

def src (a : Bool) (t : ℝ) (z u y : V 4) := motion a z u - t • y

lemma motion_cd (a : Bool) (z : V 4) : ContDiff ℝ ∞ (motion a z) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases h : a = false ∨ i < 2
  · simpa [motion,h] using (contDiff_apply ℝ ℝ i)
  · simpa only [motion,ite_eq_right h] using contDiff_const

lemma motion_eq (a : Bool) (z : V 4) : motion a z z = z := funext fun _ => ite_self ..

lemma motion_time (a : Bool) (z u : V 4) : motion a z u 0 = u 0 :=
  ite_eq_left (.inr (by decide))

def watch (R : ℝ) : Set (V 4) := closedBall 0 R ∩ {y | y 0 ∈ Icc (1/2) 2}

lemma compact_watch (R : ℝ) : IsCompact (watch R) :=
  (isCompact_closedBall ..).inter_right (isClosed_Icc.preimage (continuous_apply 0))

variable [Setup] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable [Load]

def vel (s a : Bool) (t : ℝ) (z u y : V 4) :=
  t⁻¹ • (chart s u - chart s (src a t z u y))

def jac (s : Bool) (z : V 4) := |(fderiv ℝ (chart s) z).det|

def field (W : Wavelet E F) (f : Fld E) (s a : Bool) (t : ℝ) (z u y : V 4) :=
  jac s (src a t z u y) • W.density (vel s a t z u y) (f (chart s (src a t z u y)))

variable [UIdx]

/-- Pointwise hypotheses for the shift. -/
structure Shift (R : ℝ) (s a : Bool) (t : ℝ) (z u : V 4) : Prop where
  region : ∀ y ∈ watch R, src a t z u y ∈ slab ∩ disc r ∧ dist (src a t z u y) z ≤ 1
  cover : drum ⊆ vel s a t z u '' watch R

variable {R t : ℝ} {s a : Bool} {z u : V 4}

lemma vel_der (h : Loaded) (ht : t ≠ 0) (y : V 4) :
    HasFDerivAt (vel s a t z u) (fderiv ℝ (chart s) (src a t z u y)) y := by
  have p := ((h.chartCd s).differentiable (by simp) (src a t z u y)).hasFDerivAt
  refine ((((p.comp y (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).const_sub (motion a z u)))
    |>.const_sub (chart s u)).const_smul t⁻¹).congr_fderiv ?_)
  apply ContinuousLinearMap.ext
  intro v
  simp [inv_smul_smul₀ ht]

lemma Shift.inj (g : Shift R s a t z u) (h : Loaded) (ht : t ≠ 0) :
    InjOn (vel s a t z u) (watch R) := by
  have back (y) (hy : y ∈ watch R) :
      liftRay s z (chart s (src a t z u y)) = src a t z u y := by
    obtain ⟨⟨_,hd⟩,hb⟩ := g.region y hy
    refine OnRay.lift_near ⟨hd,0,by rw [latZero,add_zero]⟩ h ?_
    have ⟨l,r⟩ := abs_le.mp ((dist_le_pi_dist _ _ 1).trans hb)
    exact ⟨by rarith [l,Real.two_le_pi],by rarith [r,Real.two_le_pi]⟩
  intro y hy y' hy' e
  have e' : chart s (src a t z u y) = chart s (src a t z u y') :=
    sub_right_inj.mp (smul_right_injective _ (inv_ne_zero ht) e)
  have ee := congrArg (liftRay s z) e'
  rw [back y hy,back y' hy'] at ee
  exact smul_right_injective _ ht (sub_right_inj.mp ee)

lemma Shift.eq (g : Shift R s a t z u) (h : Loaded) (ht : t ≠ 0)
    (W : Wavelet E F) {f : Fld E} (hf : Quiet f) :
    W.skim t f (chart s u) = ∫ y in watch R, field W f s a t z u y := by
  have c : Continuous (vel s a t z u) := continuous_iff_continuousAt.mpr
    fun y => (vel_der h ht y).continuousAt
  rw [Wavelet.skim,Wavelet.scale,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      ((compact_watch R).image c).measurableSet g.cover,
    integral_image_eq_integral_abs_det_fderiv_smul _ (compact_watch R).measurableSet
      (fun y _ => (vel_der h ht y).hasFDerivWithinAt) (g.inj h ht)]
  · refine setIntegral_congr_fun (compact_watch R).measurableSet (fun y hy => ?_)
    have hw := (g.region y hy).1.1.1
    have eq : chart s u - t • vel s a t z u y = chart s (src a t z u y) := by
      rw [vel,smul_inv_smul₀ ht,sub_sub_cancel]
    rw [eq,hf.trim_ge (by rwa [(h.ray s).time])]
    rfl
  · intro v hv
    rw [W.off v (fun hm => hv.2 (core_sub hm))]
    rfl

lemma shifts (a : Bool) (h : Loaded) {C : ℝ≥0} {d : ℝ}
    (lip : RayLip s (r/2) r C d) (hz : z ∈ slab ∩ disc (r/2)) (ht : 0 < t)
    (htime : firstTime + 3*t ≤ z 0)
    (hd : 3*t < d) (hR : 1+3*C ≤ R) (hsmall : t * (1+R) ≤ min 1 (r/2)) :
    ∀ᶠ u in 𝓝 z, Shift R s a t z u := by
  filter_upwards [
    (continuous_apply 0).continuousAt (ball_mem_nhds (z 0) (half_pos ht)),
    (motion_cd a z).continuous.continuousAt
      (show ball z t ∈ 𝓝 (motion a z z) from by rw [motion_eq]; exact ball_mem_nhds _ ht),
    (h.chartCd s).continuous.continuousAt (ball_mem_nhds _ ht)]
    with u htime' hm hc
  have hs (v : ℝ) (hv : v ∈ Icc (1/2) 2) : u 0 - t*v ∈ Icc firstTime topTime := by
    obtain ⟨l,r⟩ := abs_lt.mp (mem_ball.mp htime')
    exact ⟨by rarith [ht*hv.2,l,htime,ht],by rarith [ht*hv.1,r,hz.1.2]⟩
  constructor
  · intro y hy
    have hb : dist (src a t z u y) z ≤ min 1 (r/2) := by
      refine (dist_triangle _ (motion a z u) _).trans (le_trans ?_ hsmall)
      rw [src,dist_comm (_ - _),dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg ht.le]
      rarith [ht*(mem_closedBall_zero_iff.mp hy.1),mem_ball.mp hm]
    obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb
    refine ⟨⟨?_,?_⟩,hb₁⟩
    · change (motion a z u - t • y) 0 ∈ Icc firstTime topTime
      rw [Pi.sub_apply,motion_time]
      exact hs _ hy.2
    · have he := (transverse_dist _ _).trans hb₂
      rw [dist_eq_norm] at he
      have he := (norm_sub_norm_le _ _).trans he
      change ‖transverse _‖ < r
      rarith [he,show ‖transverse z‖ < _ from hz.2]
  · intro v hv
    let x := chart s u - t • v
    have hv' : v 0 ∈ Icc (1/2) 2 := Icc_subset_Icc (by norm_num) (by norm_num) (drum_time hv)
    have hx : x ∈ slab := by
      change x 0 ∈ Icc firstTime topTime
      rw [show x 0 = u 0 - t*v 0 by simp [x,(h.ray s).time]]
      exact hs _ hv'
    have hx' : dist x (chart s z + lat 0) ≤ 3*t := by
      rw [latZero,add_zero]
      refine (dist_triangle _ (chart s u) _).trans ?_
      unfold x
      rw [dist_comm (_ - _),dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_of_nonneg ht.le]
      rarith [ht*(drum_norm hv),mem_ball.mp hc]
    obtain ⟨p,-,ep,hp⟩ := lip.inv hz hx (hx'.trans_lt hd)
    rw [latZero,add_zero] at ep
    let y := t⁻¹ • (motion a z u - p)
    refine ⟨y,⟨mem_closedBall_zero_iff.mpr ?_,?_⟩,?_⟩
    · rw [show y = t⁻¹ • _ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        inv_mul_le_iff₀ ht, ← dist_eq_norm]
      refine (dist_triangle_right _ _ z).trans ?_
      rarith [hp,C.coe_nonneg*hx',mem_ball.mp hm,ht*hR]
    · have e : p 0 = u 0 - t*v 0 := by simpa [x,(h.ray s).time] using congrFun ep.symm 0
      change t⁻¹ * (motion a z u 0 - p 0) ∈ Icc (1/2) 2
      rw [motion_time,e,sub_sub_cancel,inv_mul_cancel_left₀ ht.ne']
      exact hv'
    · have ey : src a t z u y = p := by
        rw [src,show y = t⁻¹ • _ from rfl,smul_inv_smul₀ ht.ne',sub_sub_cancel]
      rw [vel,ey, ← ep,show x = _ - _ from rfl,sub_sub_cancel,inv_smul_smul₀ ht.ne']

end

lemma short_time : Ev (firstTime + 3*w^q ≤ rest) := by
  have hp : 0 < q - b := by unfold q; darith [Setup.b_le]
  filter_upwards [wp_lt hp (by norm_num : (0:ℝ) < 1/24)] with _ h
  have e : w^q = w^(q-b) * τ := by rw [τ, ← wp_add, sub_add_cancel]
  rw [firstTime,rest,e]
  darith [mul_lt_mul_of_pos_right h τpos]

lemma tiny {c : ℝ} (hc : 0 < c) (A : ℝ) {d : ℝ} (hd : 0 < d) :
    Ev (A * w^c < d) := by
  by_cases h : 0 < A
  · exact (wp_lt hc (div_pos hd h)).mono fun hi => (lt_div_iff₀' h).mp hi
  · exact .of_forall ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (wppos _).le).trans_lt hd)

lemma can_shift [Ready] [Pick] (s a : Bool) {t : Hy ℝ} {z : Hy (V 4)}
    (hz : Ev (z ∈ slab ∩ disc (r/2))) (ht : Ev (t ∈ Ioc 0 (w^q))) (hr : Ev (rest ≤ z 0)) :
    ∃ R : ℝ, 0 < R ∧ Ev (∀ᶠ u in 𝓝 z, Shift R s a t z u) := by
  obtain ⟨C,d,hd,lip⟩ := rayLip s (half_lt_self Setup.r_pos) le_rfl
  let R : ℝ := 1 + 3*C
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R,hR,?_⟩
  filter_upwards [loaded,lip,hz,ht,hr,short_time,tiny qp 3 hd,
    tiny qp (1+R) (lt_min zero_lt_one (half_pos Setup.r_pos))]
    with _ h lip hz ht hr hs hd hm
  exact shifts a h lip hz ht.1 (by rarith [ht.2,hs,hr])
    (by rarith [ht.2,hd]) le_rfl (by rarith [hm,hR*ht.2,ht.2])

end RodKernel

/-!
## ShiftTilt: Differentiating with a moving source

Part of tube continuation (ADS, `atube`). For the local wavelet
formula in `Shift` we bound all derivatives of the integrand. In
particular differentiating the velocity

    v = (chart(target) − chart(source))/t

need not cost the inverse scale: with the motion following the
target, tangential derivatives see a difference quotient.
-/

namespace RodKernel
open SmoothBranching.Extensions
open _root_.Set

variable [Setup]

variable {t : Hy ℝ} {z y : Hy (V 4)} {s a : Bool}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Join to target; parameter 0 at source. -/
def joint (a : Bool) (t : ℝ) (z u y : V 4) (p : ℝ) :=
  src a t z u y + p • (u - src a t z u y)

/-! ### Coordinate bounds -/

lemma src_coord (i : Fin 4) {A : Hy ℝ}
    (h : a = false ∨ i < 2 → (cost q z i)⁻¹ ≲[loss] A) :
    TiltAt loss A (cost q z) (fun u => src a t z u y i - src a t z z y i) z := by
  by_cases hi : a = false ∨ i < 2
  · simpa only [src,motion,Pi.sub_apply,ite_eq_left hi,sub_sub_sub_cancel_right] using
      (TiltAt.coord cost_nz i).mono (h hi)
  · simp only [src,motion,Pi.sub_apply,ite_eq_right hi,sub_self]
    exact .zero cost_nz

lemma slow_coord (i : Fin 4) : (cost q z i)⁻¹ ≲[loss] (w^(-q₀))⁻¹ :=
  .of_le (.of_forall (inv_nonneg.mpr (cost_pos ..).le))
    (.of_forall (inv_anti₀ (wppos _) ((wple (by norm_num [q,q₀])).trans (cost_ge ..))))

lemma joint_coord {p : Hy ℝ} (hp : Ev (p ∈ Icc 0 1)) (i : Fin 4) :
    TiltAt loss (w^(-q₀))⁻¹ (cost q z)
      (fun u => joint a t z u y p i - joint a t z z y p i) z := by
  have hs := src_coord (z := z) (t := t) (a := a) (y := y) i (fun _ => slow_coord i)
  have hb : p ≲[loss] 1 := .of_le (hp.mono fun h => h.1) (hp.mono fun h => h.2)
  have hk := ((((TiltAt.coord cost_nz i).mono (slow_coord i)).sub hs).const_smul hb)
  simp only [one_mul] at hk
  refine (hs.add hk).congr (.of_forall (Eventually.of_forall (fun u => ?_)))
  simp only [joint,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rarith

lemma gap_tilt (ht : Ev (0 < t)) (hy : ‖y‖ ≲[loss] 1)
    (ha : a = true → (rate q z)⁻¹ ≲[loss] t) :
    TiltAt loss 1 (cost q z) (fun u => t⁻¹ • (u - src a t z u y)) z := by
  have hm : TiltAt loss t (cost q z) (fun u => u - motion a z u) z := by
    refine TiltAt.pi cost_nz (fun i => ?_)
    by_cases h : a = false ∨ i < 2
    · simp only [motion,Pi.sub_apply,ite_eq_left h,sub_self]
      exact .zero cost_nz
    · simp only [motion,Pi.sub_apply,ite_eq_right h]
      refine (TiltAt.coord cost_nz i).mono ?_
      obtain ⟨ha',hi⟩ := not_or.mp h
      simp only [cost,ite_eq_right hi]
      exact ha (by simpa using ha')
  have hk := hm.const_smul (.refl t⁻¹)
  have hk' := hk.mono (B := 1) (.of_abs_le (ht.mono fun h => by rw [inv_mul_cancel₀ h.ne']))
  refine (hk'.add (.const cost_nz hy)).congr (ht.mono fun h => Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [src, sub_sub_eq_add_sub, add_sub_right_comm, smul_add, inv_smul_smul₀ h.ne']

/-! ### Jacobian -/

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

omit [Setup] in
lemma jac_expr [Load] : jac s = fun x => |(jacmat (chart s) x).det| :=
  funext fun x => congrArg abs (RayPull.det_eq _ x)

lemma jac_cd [Load] [UIdx] (h : Loaded) {x : V 4} (hx : x ∈ disc r) :
    ContDiffAt ℝ ∞ (jac s) x := by
  rw [jac_expr]
  exact (((h.chartCd s).contDiffAt.jacmat (by simp)).matrix_det).norm ℝ ((h.ray s).det x hx)

lemma jac_tilt [Pick] [Ready] (s : Bool) (hy : Ev (src a t z z y ∈ slab ∩ disc r)) :
    TiltAt loss 1 (cost q z) (fun u => jac s (src a t z u y)) z := by
  have hj := (chart_season s hy).jacmat
  have hm : SeasonAt q₀ 19 (jac s) (src a t z z y) := by
    simp only [jac_expr]
    exact hj.postWithin (within_det hj.val (given.discMargin s _ hy))
      (fun _ h => contDiffAt_id.matrix_det.norm ℝ h)
  exact (hm.tilt.mono_budget loss.base_le).comp_coord (f := fun u => src a t z u y) cost_nz
    (fun i => src_coord i (fun _ => slow_coord i))

/-! ### Velocity -/

section
variable [Load]

def speed (s a : Bool) (t : ℝ) (z u y : V 4) (p : ℝ) :=
  fderiv ℝ (chart s) (joint a t z u y p) (t⁻¹ • (u - src a t z u y))

variable [UIdx]

lemma speed_cd (h : Loaded) (t : ℝ) (z y : V 4) :
    ContDiff ℝ ∞ (fun q : V 4 × ℝ => speed s a t z q.1 y q.2) := by
  have cs : ContDiff ℝ ∞ (fun q : V 4 × ℝ => src a t z q.1 y) :=
    ((motion_cd a z).comp contDiff_fst).sub contDiff_const
  exact (((h.chartCd s).fderiv_right (by simp)).comp
    (cs.add (contDiff_snd.smul (contDiff_fst.sub cs)))).clm_apply
    ((contDiff_const (c := t⁻¹)).smul (contDiff_fst.sub cs))

lemma vel_int (h : Loaded) (t : ℝ) (z u y : V 4) :
    vel s a t z u y = ∫ p in Icc (0:ℝ) 1, speed s a t z u y p := by
  have cc : Continuous (speed s a t z u y) :=
    (speed_cd h t z y).continuous.comp (continuous_const.prodMk continuous_id)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun p => t⁻¹ • chart s (joint a t z u y p))
      _ (cc.intervalIntegrable ..)]
  · rw [joint,joint,zero_smul,add_zero,one_smul,add_sub_cancel,vel,smul_sub]
  · intro p _
    have hj : HasDerivAt (joint a t z u y) (u - src a t z u y) p := by
      simpa only [one_smul] using!
        (((hasDerivAt_id' p).smul_const (u - src a t z u y)).const_add (src a t z u y))
    rw [speed,map_smul]
    exact ((((h.chartCd s).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt p hj).const_smul t⁻¹

end

def mv : Mtx →L[ℝ] V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ))

section
variable [Pick] [Ready]

lemma speed_tilt (s : Bool) (ht : Ev (0 < t)) (hy : ‖y‖ ≲[loss] 1)
    (ha : a = true → (rate q z)⁻¹ ≲[loss] t)
    (hz : Ev (z ∈ slab ∩ disc r)) (hr : Ev (src a t z z y ∈ slab ∩ disc r))
    {p : Hy ℝ} (hp : Ev (p ∈ Icc 0 1)) :
    TiltAt loss 1 (cost q z) (fun u => speed s a t z u y p) z := by
  have hj : Ev (joint a t z z y p ∈ slab ∩ disc r) :=
    filter_all _ => (convex_slabTo.inter (disc_convex r)).add_smul_sub_mem ¡hr ¡hz ¡hp
  have hb := ((chart_season s hj).jacmat.tilt.mono_budget loss.base_le).comp_coord
    (f := fun u => joint a t z u y p) cost_nz (joint_coord hp)
  have he := hb.bilinear mv (gap_tilt ht hy ha)
  simp only [one_mul] at he
  exact he.congr (.of_forall (Eventually.of_forall fun u => (jacmat_mulVec ..).symm))

lemma vel_tilt (s : Bool) (ht : Ev (0 < t)) (hy : ‖y‖ ≲[loss] 1)
    (ha : a = true → (rate q z)⁻¹ ≲[loss] t)
    (hz : Ev (z ∈ slab ∩ disc r)) (hr : Ev (src a t z z y ∈ slab ∩ disc r)) :
    TiltAt loss 1 (cost q z) (fun u => vel s a t z u y) z := by
  refine TiltAt.congr ?_ (filter_all _ =>
    Eventually.of_forall (fun u => vel_int ¡loaded t z u y))
  refine layers_tilt (.of_forall (by intro; exact isCompact_Icc)) (.const _) cost_nz
    (loaded.mono fun h _ _ => (speed_cd h t z y).contDiffAt) ?_
  intro c hc
  refine ⟨∅,.of_forall MeasurableSet.empty,?_,fun p hp _ => ?_⟩
  · simp only [inter_empty,measureReal_empty]
    exact .zero
  · exact (speed_tilt s ht hy ha hz hr hp).mono (by
      simpa using wp_bound (show -c ≤ 0 by rarith [hc]))

/-! ### Moving field integrand -/

omit [Pick] [Ready] in
lemma density_jet (W : Wavelet E F) (y : Hy (V 4)) :
    AllJetAt loss 1 W.density y := by
  by_cases h : Ev (y ∈ drumCore)
  · exact .of_compact compact_drum (fun _ _ => W.cd.contDiffAt)
      (h.mono fun hi => core_sub hi)
  · exact AllJetAt.zero.congr ((ev_not.mpr h).mono fun hi =>
      (drumCore_closed.isOpen_compl.eventually_mem hi).mono (fun _ => W.off _))

lemma field_tilt (W : Wavelet E F) {f : HF E} {j : ℕ} {v : ℝ}
    (hf : Rod q s j v f)
    (ht : Ev (0 < t)) (hy : ‖y‖ ≲[loss] 1)
    (ha : a = true → (rate q z)⁻¹ ≲[loss] t)
    (hm : a = false → rate q (src a t z z y) ≲[loss] rate q z)
    (hz : Ev (z ∈ slab ∩ disc r)) (hr : Ev (src a t z z y ∈ slab ∩ disc r)) :
    TiltAt loss (w^v * rate q (src a t z z y)^j) (cost q z)
      (fun u => field W f s a t z u y) z := by
  have hc (i : Fin 4) (hi : a = false ∨ i < 2) :
      (cost q z i)⁻¹ ≲[loss] (cost q (src a t z z y) i)⁻¹ := by
    by_cases h : i < 2
    · simp only [cost,ite_eq_left h]
      exact .refl _
    simp only [cost,ite_eq_right h]
    exact inv_rate_compare (hm (hi.resolve_right h))
  have h₁ := (hf.tilt hr).comp_coord (f := fun u => src a t z u y) cost_nz
    (fun i => src_coord i (hc i))
  have h₂ := (vel_tilt s ht hy ha hz hr).post (density_jet W _)
  have h₃ := (jac_tilt s hr).smul (h₂.clm_apply h₁)
  simp only [one_mul] at h₃
  exact h₃

end

lemma field_cd [UIdx] [Load] (h : Loaded) (W : Wavelet E F) {f : Fld E}
    (hf : Fine f) {t : ℝ} {z y : V 4} (hr : src a t z z y ∈ disc r) :
    ContDiffAt ℝ ∞ (Function.uncurry (field W f s a t z)) (z,y) := by
  have cs : ContDiff ℝ ∞ (Function.uncurry (src a t z)) :=
    ((motion_cd a z).comp contDiff_fst).sub
      ((contDiff_const (c := t)).smul contDiff_snd)
  have cp := (h.chartCd s).comp cs
  have cv : ContDiff ℝ ∞ (Function.uncurry (vel s a t z)) :=
    (contDiff_const (c := t⁻¹)).smul (((h.chartCd s).comp contDiff_fst).sub cp)
  have cj := (jac_cd (s := s) h hr).comp (f := Function.uncurry (src a t z)) (z,y) cs.contDiffAt
  exact cj.smul
    (((W.cd.comp cv).clm_apply (hf.cd.comp cp)).contDiffAt)

end RodKernel

/-!
## Short: Profiles under short primitives

Part of tube continuation (ADS, `atube`). The main estimate for the
short-range part of a primitive acting on a sheet profile.

At a fixed scale t we compare to the local radius d (smaller of
tangential scale and transverse girth):
* For t ≪ d, move the source of the wavelet with the target. Then
  the source remains at comparable radius.
* Otherwise, freeze its transverse coordinates; motion in just
  tangential directions is affordable even where the integrand is
  deepest. Now we use integration over the variables spanning
  the transverse directions. A depth k then costs at most
  t^(−k), up to subpower losses, since k ≤ 2.

Hence we can trade one depth of the input for the cost of a logarithmic
scale integral. The moving source formula and integrand bounds are in
`Shift`; here we do the two integrations.
-/

namespace RodKernel
open scoped Ultra.Grow
open Set Metric

variable [Setup]

/-! ### Inner layers -/

lemma inner_bad (z : Hy (V 4)) (a : Bool) {t : Hy ℝ} (ht : Ev (0 < t))
    {R : ℝ} (hR : 0 < R) (c : ℝ) :
    ∃ S : Zone, Ev (MeasurableSet S) ∧
      volume.real (watch R ∩ S) ≲[loss] w^c ∧
      Ev (∀ y ∈ watch R, y ∉ S → t*w^(c/2) ≤ ‖transverse (src a t z z y)‖) := by
  let p : Hy (V 4) := -(t⁻¹ • z)
  refine ⟨(fun y => p + y) ⁻¹' Hit.box p R (w^(c/2)), ?_,?_,?_⟩
  · exact .of_forall (measurableSet_Icc.preimage (measurable_const.add measurable_id))
  · apply loss.of_bound
    refine le_bound (c := (2*R)^2*2^2) (.of_forall measureReal_nonneg) (.of_forall ?_)
    intro _
    apply ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (by positivity) (wppos _).le)
    refine (measure_mono inter_subset_right).trans ?_
    rw [measure_preimage_add,Hit.vol_box _ hR.le (wppos _).le,
      mul_pow (2:ℝ) (w^_),sq (w^_), ← wp_add,add_halves,mul_assoc]
  · filter_upwards [ht] with _ ht
    intro y hy hn
    by_contra! h
    apply hn
    refine Hit.mem_box ?_ ?_
    · rw [dist_eq_norm,add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hy.1
    · change ‖transverse _‖ < _
      have e : src a t z z y = -(t • (p + y)) := by
        rw [src,motion_eq,smul_add]
        simp only [p,smul_neg,smul_inv_smul₀ ht.ne',neg_add_rev,neg_neg]
        abel
      have ee : transverse (src a t z z y) = -(t • transverse (p + y)) := by rw [e]; rfl
      rw [ee,norm_neg,norm_smul,Real.norm_of_nonneg ht.le] at h
      exact lt_of_mul_lt_mul_left h ht.le

variable {t : Hy ℝ} {z y : Hy (V 4)} {d : ℝ} {j : ℕ}

inductive Case (t : Hy ℝ) (z : Hy (V 4)) : Bool → Prop where
  | below (h : t ≺[loss] (rate q z)⁻¹) : Case t z false
  | above (h : (rate q z)⁻¹ ≲[loss] t) : Case t z true

lemma nearby {a : Bool} (ht : t ≺[loss] (rate q z)⁻¹) (hy : ‖y‖ ≲[loss] 1) :
    rate q (src a t z z y) ≲[loss] rate q z := by
  refine rate_compare_girth le_rfl (halo_girth (p := q) ?_).2
  have hc : ‖cost q z‖ ≲[loss] rate q z :=
    .of_le (.of_forall (norm_nonneg _)) (.of_forall
      ((pi_norm_le_iff_of_nonneg (rate_pos ..).le).mpr
        (fun i => by rw [Real.norm_of_nonneg (cost_pos ..).le]; exact cost_le ..)))
  have hk : ‖cost q z‖ * (|t| * ‖y‖) ≺[loss] 1 := by
    have hp : Ev (0 < rate q z) := .of_forall (rate_pos ..)
    ugrow [hc,ht,hy,hp]
  exact fun b => hk (b.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro _
    rw [src,motion_eq,sub_right_comm,sub_self,zero_sub]
    exact (norm_mul_le ..).trans (by rw [norm_neg,norm_smul,Real.norm_eq_abs])))))

lemma cap_high (z : Hy (V 4)) (h : 2 ≤ d) : rate q z ≲[loss] w^(-d) :=
  (rate_bound (by norm_num [q])).trans
    (by simpa only [Real.rpow_neg_one] using wp_bound (show -d ≤ -1 by rarith [h]))

lemma charge (hj : j ≤ 1) {a : Bool} (h : Case t z a)
    (ht : Ev (t ∈ Ioc 0 (w^q))) (hd : Ev (w^d ≤ t) ∨ 2 ≤ d) (hy : ‖y‖ ≲[loss] 1)
    {c : ℝ} (hc : 0 < c)
    (hg : Ev (t*w^(c/2) ≤ ‖transverse (src a t z z y)‖ ∨ 2 ≤ c)) :
    rate q (src a t z z y) ^ (j+1) ≲[loss] rate q z ^ j * w ^ (-d) * w ^ (-c) := by
  have hp : Ev (0 < t) := ht.mono fun h => h.1
  have hr : Ev (0 < rate q z) := .of_forall (rate_pos ..)
  have htw (he : Ev (w^d ≤ t)) : t⁻¹ ≲[loss] w^(-d) :=
    .of_le (hp.mono fun h => inv_nonneg.mpr h.le) (he.mono fun h => by
      rw [wpneg]; exact inv_anti₀ (wppos _) h)
  cases h with
  | below h =>
    refine ((nearby h hy).pow _).trans ?_
    have h₁ : rate q z ≲[loss] w^(-d) :=
      hd.elim (fun he => .trans (by ugrow [h,hp,hr]) (htw he)) (cap_high _)
    have h₂ : 1 ≲[loss] w^(-c) := by simpa using wp_bound (neg_nonpos.mpr hc.le)
    simpa only [pow_succ,mul_one] using
      ((Budget.Bound.refl (rate q z ^ j)).mul h₁).mul h₂
  | above h =>
    have h₁ : t⁻¹ ≲[loss] rate q z := by ugrow [h,hp,hr]
    have h₂ := hd.elim htw (fun he => h₁.trans (cap_high _ he))
    refine .trans (.of_le (.of_forall (pow_nonneg (rate_pos ..).le _)) ?_)
      (((h₁.pow j).mul h₂).mul (.refl _))
    filter_upwards [ht,hg] with _ ht hg
    rw [← pow_succ]
    exact two_dim (by omega) hc ht.1 ht.2 hg

/-! ### Fixed scale -/

variable {s : Bool} {v : ℝ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (W : Wavelet E F) {f : HF E}

section
variable [Ready] [Pick]

lemma short_pos (hf : Rod q s (j+1) v f) (hq : Ev (Quiet f)) (hj : j ≤ 1)
    (hz : Ev (z ∈ slab ∩ disc (r/2))) (hr : Ev (rest ≤ z 0))
    (ht : Ev (t ∈ Ioc 0 (w^q))) (hd : Ev (w^d ≤ t) ∨ 2 ≤ d) :
    TiltAt loss (w^v * rate q z ^ j * w^(-d)) (cost q z) (W.skim t f ∘ chart s) z := by
  obtain ⟨a,ha⟩ : ∃ a, Case t z a := by
    by_cases h : (rate q z)⁻¹ ≲[loss] t
    · exact ⟨_,.above h⟩
    · exact ⟨_,.below h⟩
  obtain ⟨R,hR,sh⟩ := can_shift s a hz ht hr
  have hp := ht.mono fun h => h.1
  have sg := sh.mono fun h => h.self_of_nhds
  refine TiltAt.congr ?_ (filter_all _ =>
    (¡sh).mono fun u h => h.eq ¡loaded (¡hp).ne' W ¡hq)
  refine layers_tilt (g := field W f s a t z) (.of_forall (by intro; exact compact_watch R))
    (.const _) cost_nz (filter_all _ => fun y hy => field_cd ¡loaded W (¡hf.fine)
      ((¡sg).region y hy).1.2) ?_
  intro c hc
  obtain ⟨S,hS,hv,he⟩ := inner_bad z a hp hR c
  refine ⟨S,hS,hv,fun y hy ho => ?_⟩
  have hb : ‖y‖ ≲[loss] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _))
      (hy.mono fun h => mem_closedBall_zero_iff.mp h.1)) (.const _)
  have hi : Ev (t*w^(c/2) ≤ ‖transverse (src a t z z y)‖ ∨ 2 ≤ c) := by
    rcases ho with ho|ho
    · exact filter_all _ => Or.inl ((¡he) _ ¡hy ¡ho)
    · exact .of_forall (.inr ho)
  refine (field_tilt W hf hp hb ?_ ?_
    (hz.mono fun h => ⟨h.1,disc_mono (half_le_self Setup.r_pos.le) h.2⟩)
    (filter_all _ => ((¡sg).region y ¡hy).1)).mono ?_
  · rintro rfl
    cases ha with | above h => exact h
  · rintro rfl
    cases ha with | below h => exact nearby h hb
  · simpa only [mul_assoc] using
      (Budget.Bound.refl (w^v)).mul (charge hj ha ht hd hb hc hi)

end

lemma skim_zero [UIdx] (f : Fld E) (x : V 4) :
    W.skim 0 f x = (∫ y in drum, W.density y) (trim f x) := by
  rw [ContinuousLinearMap.integral_apply (W.cd.continuous.continuousOn.integrableOn_compact
    compact_drum)]
  simp only [Wavelet.skim,Wavelet.scale,zero_smul,sub_zero]

lemma skim_cd [UIdx] [Load] (h : Loaded) {f : Fld E} (hf : Fine f) :
    ContDiff ℝ ∞ (fun p : V 4 × ℝ => W.skim p.2 f (chart s p.1)) := by
  simp only [Wavelet.skim,Wavelet.scale]
  refine contDiff_iff_contDiffAt.mpr (fun _ => contDiffAt_setIntegral_compact compact_drum
    (fun _ _ => ?_) (by simp))
  exact ((W.cd.comp contDiff_snd).clm_apply
    (hf.trim.cd.comp (((h.chartCd s).comp contDiff_fst.fst).sub
      (contDiff_fst.snd.smul contDiff_snd)))).contDiffAt

variable [Ready] [Pick]

lemma short_skim (hf : Rod q s (j+1) v f) (hq : Ev (Quiet f)) (hj : j ≤ 1)
    (hz : Ev (z ∈ slab ∩ disc (r/2))) (hr : Ev (rest ≤ z 0))
    (ht : Ev (t ∈ Icc 0 (w^q))) (hd : Ev (w^d ≤ t) ∨ 2 ≤ d) :
    TiltAt loss (w^v * rate q z ^ j * w^(-d)) (cost q z) (W.skim t f ∘ chart s) z := by
  by_cases hp : Ev (0 < t)
  · exact short_pos W hf hq hj hz hr (filter_all _ => ⟨¡hp,(¡ht).2⟩) hd
  have he := hd.resolve_left (fun hi => hp (hi.mono fun h => (wppos _).trans_le h))
  have hg := (hf.tilt (hz.mono fun h => ⟨h.1,disc_mono (half_le_self Setup.r_pos.le) h.2⟩)).map
    (∫ y in drum, W.density y)
  simp only [pow_succ, ← mul_assoc] at hg
  refine (hg.mono (.mul .rfl (cap_high z he))).congr ?_
  filter_upwards [loaded,hq,hr,ht,ev_not.mpr hp] with _ h hq hr ht hp
  filter_upwards [(continuous_apply 0).continuousAt (lt_mem_nhds
      (first_rest.trans_le hr))] with u hu
  change W.skim t f _ = _
  rw [le_antisymm (le_of_not_gt hp) ht.1,skim_zero,hq.trim_ge (by
    rw [(h.ray s).time]; exact le_of_lt hu)]
  rfl

/-! ### Outer layers: integrate in scale -/

lemma short [CompleteSpace F] (hf : Rod q s (j+1) v f)
    (hq : Ev (Quiet f)) (hj : j ≤ 1) (hz : Ev (z ∈ slab ∩ disc (r/2)))
    {α : ℝ} (hα : q ≤ α) :
    TiltAt loss (w^v * rate q z ^ j) (cost q z) (W.run (w^α) f ∘ chart s) z := by
  by_cases hn : Ev (z 0 < rest)
  · refine (TiltAt.zero cost_nz).congr ?_
    filter_upwards [hn,loaded,hq] with _ hn h hq
    filter_upwards [(continuous_apply 0).continuousAt (gt_mem_nhds hn)] with u hu
    let m := Mode.range (w^α)
    have hm : 0 ≤ m.radius := (wppos _).le
    change W.act m f (chart s u) = 0
    rw [← W.trim_act hm hq]
    exact (W.quiet_act hm hq).trim_le_rest (by rw [(h.ray s).time]; exact le_of_lt hu)
  have hr := (ev_not.mpr hn).mono fun h => le_of_not_gt h
  simp only [Wavelet.run_integral,Function.comp_def]
  refine layers_tilt (g := fun u t => W.skim t f (chart s u))
    (.of_forall (by intro; exact isCompact_Icc)) ?_ cost_nz
    (filter_all _ => fun _ _ => (skim_cd W ¡loaded ¡hf.fine).contDiffAt) ?_
  · exact .of_le (.of_forall measureReal_nonneg) (.of_forall (by
      intro _
      rw [Real.volume_real_Icc_of_le (wppos _).le,sub_zero]
      exact wp1 (qp.le.trans hα)))
  · intro d _
    refine ⟨Icc 0 (w^d),.of_forall measurableSet_Icc,?_,fun t ht hg => ?_⟩
    · refine .of_le (.of_forall measureReal_nonneg) (.of_forall
        ((measureReal_mono inter_subset_right isCompact_Icc.measure_lt_top.ne).trans ?_))
      rw [Real.volume_real_Icc_of_le (wppos _).le,sub_zero]
    · exact short_skim W hf hq hj hz hr
        (ht.mono fun h => Icc_subset_Icc le_rfl (wple hα) h)
        (hg.imp_left fun e =>
          filter_all _ => le_of_not_gt fun h => (¡e) ⟨(¡ht).1,h.le⟩)

end RodKernel

/-!
## Rod: Retarded primitives on sheet profiles

Part of tube continuation (ADS, `atube`). Proof of `KernelRodAPI`.
The short-scale estimates are in `Short` (see its introduction);
the smoother long-scale remainder is in `Tail`. Here we add support
bookkeeping; we localize the result globally to a sheet tube for
convenience (outside the slab we don't need estimates or equality).
-/

namespace RodKernel
open Set
variable [Setup] {s : Bool} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (W : Wavelet E F)

lemma nearby_support [UIdx] {f : Fld E} (α : ℝ) {x : V 4} (hx : x ∈ slab)
    (h : W.run (w^α) f x ≠ 0) :
    ∃ y ∈ slab, dist x y ≤ 2*w^α ∧ f y ≠ 0 := by
  by_contra! hn
  have e := W.run_eq (wppos α).le hx (g := 0)
    (fun y hy => hn y hy.1 ((dist_comm _ _).trans_le hy.2))
  exact h (e.trans (congrFun (W.act_zero (.range _)) _))

variable [Pick] [Ready] {α : ℝ} {e : Bool} {j : ℕ} {v : ℝ} {f : HF E}

lemma thin (hf : Puff α e s j v f) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x ∈ slab, W.run (w^α) f x ≠ 0 → x ∈ tube s (C*w^α)) := by
  obtain ⟨C,hC,h⟩ := hf.thin
  have hm := half_lt_self Setup.r_pos
  obtain ⟨B,d,hd,lip⟩ := rayLip s hm le_rfl
  refine ⟨C + 2*B,by positivity,?_⟩
  filter_upwards [h,lip,tiny hα C (half_pos Setup.r_pos),tiny hα 2 hd,loaded]
    with _ h lip hc hd l x hx hx'
  obtain ⟨y,hy,hxy,hy'⟩ := nearby_support W α hx hx'
  obtain ⟨z,hz,k,rfl⟩ := h y hy hy'
  have hz' := disc_mono hc.le hz
  have hz'' : OnRay s (chart s z + lat k) z := ⟨disc_mono hm.le hz',k,rfl⟩
  obtain ⟨z',-,e,b⟩ := lip.inv ⟨(hz''.inSlab l).mp hy,hz'⟩ hx (hxy.trans_lt hd)
  refine ⟨z',?_,k,e⟩
  change ‖transverse z'‖ < _
  have b' := (transverse_dist z' z).trans b
  rw [dist_eq_norm] at b'
  rarith [(norm_sub_norm_le _ _).trans b',show ‖transverse z‖ < _ from hz,B.coe_nonneg*hxy]

omit [Ready] in
lemma early (hf : Puff α e s j v f) (hα : q ≤ α) (he : e = true) :
    ∃ C : ℝ, 0 < C ∧ Ev (∀ x ∈ slab,
      W.run (w^α) f x ≠ 0 → x 0 ≤ crossing + C*w^q) := by
  obtain ⟨C,hC,h⟩ := hf.early he
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [h] with _ h x hx hx'
  obtain ⟨y,hy,hxy,hy'⟩ := nearby_support W α hx hx'
  have b := (le_abs_self _).trans ((dist_le_pi_dist x y 0).trans hxy)
  rarith [b,h y hy hy', wple hα]

lemma collar_product {a c : ℝ} (ha : 0 ≤ a) (hc : a < c) (hc' : c < r/2)
    (hf : Puff α e s (j+1) v f) (hα : q ≤ α) (hj : j ≤ 1)
    (z : Hy (V 4)) (hz : Ev (z ∈ slab ∩ disc r)) :
    TiltAt loss (w^v * rate q z ^ j) (cost q z)
      ((fun x => viaRay s (rayCut a c) x • W.run (w^α) f x) ∘ chart s) z := by
  have eq : Ev (viaRay s (rayCut a c) ∘ chart s =ᶠ[𝓝 z] rayCut a c) := by
    filter_upwards [loaded,hz] with _ h hz
    filter_upwards [(disc_open _).eventually_mem hz.2] with u hu using h.via_chart s rayCut_per hu
  by_cases hi : Ev (z ∈ disc (r/2))
  · have h₁ : TiltAt loss 1 (cost q z) (viaRay s (rayCut a c) ∘ chart s) z :=
      (((rayCut_season (n := 0) qp.le (hz.mono fun h => h.2)).tilt.mono_budget
        loss.base_le).mono_rate slow_cost).congr eq
    have h₂ := h₁.smul (short W hf.toRod hf.quiet hj
      (filter_all _ => ⟨(¡hz).1,¡hi⟩) hα)
    simp only [one_mul] at h₂
    exact h₂
  · refine (TiltAt.zero cost_nz).congr ?_
    filter_upwards [eq,ev_not.mpr hi] with _ eq hi
    have hw : c < ‖transverse z‖ := hc'.trans_le (le_of_not_gt hi)
    filter_upwards [eq,transverseL.continuous.norm.continuousAt (lt_mem_nhds hw)]
      with u eu hu
    rw [Function.comp_apply]
    change viaRay s _ (chart s u) = _ at eu
    change c < ‖transverse u‖ at hu
    rw [eu,rayCut_zero ha hc (not_lt_of_ge hu.le),zero_smul]

lemma finish (hf : Puff α e s (j+1) v f) (hα : q ≤ α) (hj : j ≤ 1) :
    ∃ g : HF F, Puff α e s j v g ∧
      Ev (slab.EqOn (W.run (w^α) f) g) ∧ Spot slab α (v - 5*α) (W.send f - g) := by
  obtain ⟨C,hC,h⟩ := thin W hf (qp.trans_le hα)
  obtain ⟨c,hc,hc'⟩ := exists_between (half_pos Setup.r_pos)
  obtain ⟨a,ha,hac⟩ := exists_between hc
  have hr := hc'.trans (half_lt_self Setup.r_pos)
  let g : HF F := fun x => viaRay s (rayCut a c) x • W.run (w^α) f x
  have hq : Ev (Quiet g) := by
    filter_upwards [loaded,hf.quiet] with _ l hq
    exact Quiet.bilin (ContinuousLinearMap.lsmul ℝ ℝ)
      (l.rayCut_fine s ha.le hac hr)
      (W.quiet_act (m := .range _) (wppos _).le hq)
  have eq : Ev (slab.EqOn (W.run (w^α) f) g) := by
    filter_upwards [loaded,h,tiny (qp.trans_le hα) C ha] with _ l h ht
    intro x hx
    unfold g
    by_cases hz : W.run (w^α) f x = 0
    · rw [hz,smul_zero]
    rw [l.rayCut_inner ha.le hac hr (subset_closure (tube_mono ht.le (h x hx hz))),one_smul]
  have hg : Ev (InTube s g) := .of_forall (fun x hx => by
    unfold g
    rw [via_rayCut_off ha.le hac (fun hm => hx (subset_closure (tube_mono hc'.le hm))),zero_smul])
  have rod := Rod.ofTilt (hq.mono fun h => h.toFine) hg
    (collar_product W ha.le hac hc' hf hα hj)
  refine ⟨g, ⟨rod,hq,⟨C,hC,?_⟩,?_⟩, eq, ?_⟩
  · filter_upwards [h,eq] with _ h eq x hx
    rw [← eq hx]; exact h x hx
  · intro he
    obtain ⟨B,hB,h⟩ := early W hf hα he
    refine ⟨B,hB,?_⟩
    filter_upwards [h,eq] with _ h eq x hx
    rw [← eq hx]; exact h x hx
  · exact (tail W hf.toRod hf.quiet (by omega) hα).eqOn (span.mono fun h => h.start)
      (filter_all _ => (W.fine_send ¡hf.fine).sub (¡hq).toFine)
      (eq.mono fun h _ hx => by rw [Pi.sub_apply,Pi.sub_apply,h hx])

end RodKernel

theorem rodProvider : KernelRodAPI where
  on_puff W _ hα _ _ _ _ hj _ _ hf := RodKernel.finish W hf hα.le hj

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.rodProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
