module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDODefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOSymbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Estimates for box mollification and symbol interpolation

Cf. V A3.2 smoothing limited-regularity symbols. Here we use variable-scale
box kernels with finite-difference moment corrections. Re-center to
differentiate the kernel; use finite differences and the mean value theorem
to bound the error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter Topology Ultra MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {n : ℕ}

variable {b : Budget} {ρ δ ρ' δ' m ε : ℝ}

namespace Moll

/-! ## Small boxes -/

public theorem brk_shift_le (hρ : ρ ≤ 1) (ξ : V n) {h : V n}
    (hh : ‖h‖ ≤ 4 * radius n) :
    |brk (ξ + brk ξ ^ ρ • h) - brk ξ| ≤ brk ξ / 2 := by
  refine (abs_brk_sub_le ..).trans ?_
  rw [Fintype.card_fin, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (brk_pos _) _)]
  calc
    _ ≤ (n + 1 : ℝ) * (brk ξ ^ (1 : ℝ) * (4 * radius n)) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_le_brk ξ) hρ) hh
          (norm_nonneg _) (Real.rpow_nonneg (brk_pos _).le _))
        (mul_nonneg (Real.rpow_nonneg (brk_pos _).le _) (norm_nonneg _)) (by positivity)
    _ = _ := by rw [Real.rpow_one]; unfold radius; field_simp; ring

public theorem brk_shift_same (hρ : ρ ≤ 1) (ξ : Hy (V n)) {h : Hy (V n)}
    (hh : Ev (‖h‖ ≤ 4 * radius n)) : brk (ξ + brk ξ ^ ρ • h) ≐[b] brk ξ := by
  have h' : Ev (brk ξ / 2 ≤ brk (ξ + brk ξ ^ ρ • h) ∧
      brk (ξ + brk ξ ^ ρ • h) ≤ 2 * brk ξ) :=
    hh.mono fun hh => by constructor <;> linarith [abs_le.mp (brk_shift_le hρ ξ hh)]
  ugrow [h', brk_ev ξ]

public theorem brk_zoom_same (hρ : ρ ≤ 1) (δ) (z : Hy (PS n)) {h : Hy (PS n)}
    (hh : Ev (‖h‖ ≤ 4 * radius n)) : brk (symZoom ρ δ z h).2 ≐[b] brk z.2 :=
  brk_shift_same hρ z.2 (hh.mono fun h => (norm_snd_le _).trans h)

/-! ## Change of variables for mollification -/

lemma det_box (s t : ℝ) :
    LinearMap.det (boxScale (n := n) s t).toLinearMap = s ^ n * t ^ n := by
  change LinearMap.det (LinearMap.prodMap (s • (LinearMap.id : V n →ₗ[ℝ] V n))
    (t • (LinearMap.id : V n →ₗ[ℝ] V n))) = _
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul]
  simp

local instance : Measure.IsAddHaarMeasure (volume : Measure (PS n)) := by
  exact inferInstanceAs (Measure.IsAddHaarMeasure (volume.prod volume : Measure (PS n)))

lemma box_integral {f : PS n → ℂ} (hf : Continuous f) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ u, f (boxScale s t u) = (s⁻¹ ^ n * t⁻¹ ^ n) • ∫ u, f u := by
  let L := (boxScale (n := n) s t).toLinearMap
  have hc : Continuous (L : PS n → PS n) := (boxScale s t).continuous
  have hp : 0 < LinearMap.det L := by rw [det_box]; positivity
  change ∫ u, f (L u) = _
  rw [← integral_map hc.aemeasurable hf.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hp.ne',
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hp), det_box, inv_pow, inv_pow, mul_inv]

lemma recenter {f : PS n → ℂ} (hf : Continuous f) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : PS n) :
    ∫ u, f u = ∫ v, (s ^ n * t ^ n) • f (boxScale s t (v - h)) := by
  have hop := measurePreserving_add_left volume (-h)
  simp only [sub_eq_neg_add]
  rw [integral_smul, ← integral_map (f := fun x => f (boxScale s t x)) hop.measurable.aemeasurable
    ((hf.comp (boxScale _ _).continuous).aestronglyMeasurable), hop.map_eq,
    box_integral hf hs ht, inv_pow, inv_pow, ← mul_inv, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

def shrink (r e q : ℝ) := (r * q ^ e)⁻¹

def ratio (ρ δ : ℝ) (z h : PS n) := (brk z.2)⁻¹ * brk (symZoom ρ δ z h).2

def density (ρ δ r : ℝ) (x : ℝ × PS n) : ℝ :=
  let s := shrink r (-δ) x.1
  let t := shrink r ρ x.1
  s ^ n * t ^ n * kernel n (boxScale s t x.2)

def recentered (ρ δ r : ℝ) (a : PS n → ℂ) (z v h : PS n) : ℂ :=
  density ρ δ r (ratio ρ δ z h, v - h) • a (symZoom ρ δ z v)

variable {r : ℝ}

lemma ratio_pos (ρ δ) (z h : PS n) : 0 < ratio ρ δ z h :=
  mul_pos (inv_pos.mpr (brk_pos _)) (brk_pos _)

lemma shrink_pos (hr : 0 < r) (e) {q : ℝ} (hq : 0 < q) : 0 < shrink r e q :=
  inv_pos.mpr (mul_pos hr (Real.rpow_pos_of_pos hq _))

lemma shrink_cancel (hr : 0 < r) (ρ δ) (z h : PS n) (e) :
    brk (symZoom ρ δ z h).2 ^ e * (r * shrink r e (ratio ρ δ z h)) = brk z.2 ^ e := by
  have hp := Real.rpow_pos_of_pos (brk_pos (symZoom ρ δ z h).2) e
  rw [shrink, ratio, ← div_eq_inv_mul, Real.div_rpow (brk_pos _).le (brk_pos _).le]
  field_simp

lemma shrink_zoom (hr : 0 < r) (ρ δ) (z h v : PS n) :
    let q := ratio ρ δ z h
    symZoom ρ δ (symZoom ρ δ z h)
      (r • boxScale (shrink r (-δ) q) (shrink r ρ q) (v - h)) = symZoom ρ δ z v := by
  let q := ratio ρ δ z h
  refine Prod.ext ?_ ?_
  · change _ + _ + brk (symZoom ρ δ z h).2 ^ (-δ) •
      (r • shrink r (-δ) q • (v.1 - h.1)) = _ + _
    rw [smul_smul r, smul_smul, shrink_cancel hr, smul_sub, add_assoc, add_sub_cancel]
  · change _ + _ + brk (symZoom ρ δ z h).2 ^ ρ •
      (r • shrink r ρ q • (v.2 - h.2)) = _ + _
    rw [smul_smul r, smul_smul, shrink_cancel hr, smul_sub, add_assoc, add_sub_cancel]

lemma avg_recenter (hr : 0 < r) (ρ δ) {a : PS n → ℂ} (ha : Continuous a) (z h) :
    avg ρ δ r a (symZoom ρ δ z h) = ∫ v, recentered ρ δ r a z v h := by
  have hc : Continuous fun u => a (symZoom ρ δ (symZoom ρ δ z h) (r • u)) :=
    ha.comp ((symZoom_cd (k := 0)).continuous.comp (continuous_id.const_smul r))
  have hp := ratio_pos ρ δ z h
  rw [avg_apply, mean_integral hc.continuousOn,
    recenter (f := fun u => kernel n u • a (symZoom ρ δ (symZoom ρ δ z h) (r • u)))
      (kernel_cont.smul hc) (shrink_pos hr (-δ) hp) (shrink_pos hr ρ hp) h]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [shrink_zoom hr, smul_smul]
  rfl

lemma shrink_cd (hr : 0 < r) (e : ℝ) {q} (hq : 0 < q) :
    ContDiffAt ℝ ∞ (shrink r e) q :=
  (contDiffAt_const (c := r) |>.mul
    (contDiffAt_id.rpow (contDiffAt_const (c := e)) hq.ne')).inv
      (mul_pos hr (Real.rpow_pos_of_pos hq _)).ne'

lemma density_cd (hr : 0 < r) (ρ δ) {x : ℝ × PS n} (hx : 0 < x.1) :
    ContDiffAt ℝ ∞ (density ρ δ r) x := by
  have h (e) : ContDiffAt ℝ ∞ (fun z => shrink r e z.1) x :=
    (shrink_cd hr e hx).comp x contDiffAt_id.fst
  have hbox : ContDiffAt ℝ ∞
      (fun z => boxScale (shrink r (-δ) z.1) (shrink r ρ z.1) z.2) x :=
    ((h _).smul contDiffAt_id.snd.fst).prodMk ((h _).smul contDiffAt_id.snd.snd)
  exact (((h _).pow n).mul ((h _).pow n)).mul ((kernel_spec _).1.contDiffAt.comp x hbox)

lemma recentered_cont (hr : 0 < r) (ρ δ) {a : PS n → ℂ} (ha : Continuous a) (z h) :
    Continuous fun v => recentered ρ δ r a z v h := by
  have hd : Continuous fun v => density ρ δ r (ratio ρ δ z h, v - h) :=
    continuous_iff_continuousAt.2 fun v => ContinuousAt.comp
      (f := fun v => (ratio ρ δ z h, v - h))
      (density_cd hr ρ δ (ratio_pos ..)).continuousAt
      ((continuous_const.prodMk (continuous_id.sub continuous_const)).continuousAt)
  exact hd.smul (ha.comp ((symZoom_cd (k := 0)).continuous))

def wide (n : ℕ) : Set (PS n) := Metric.closedBall 0 (4 * radius n)

lemma mem_wide {h : PS n} : h ∈ wide n ↔ ‖h‖ ≤ 4 * radius n :=
  mem_closedBall_zero_iff

lemma wide_compact (n : ℕ) : IsCompact (wide n) := isCompact_closedBall ..

lemma box_bound {s t : ℝ} (hs : 1 / 2 ≤ s) (ht : 1 / 2 ≤ t) {z : PS n}
    (hz : boxScale s t z ∈ ball n) : ‖z‖ ≤ 2 * radius n := by
  have h {v : V n} {w : ℝ} (hw : 1 / 2 ≤ w) (hv : ‖w • v‖ ≤ radius n) : ‖v‖ ≤ 2 * radius n := by
    rw [norm_smul, Real.norm_eq_abs] at hv
    linarith [mul_le_mul_of_nonneg_right (hw.trans (le_abs_self w)) (norm_nonneg v)]
  have hz' := mem_closedBall_zero_iff.mp hz
  exact max_le (h hs ((norm_fst_le _).trans hz')) (h ht ((norm_snd_le _).trans hz'))

lemma avg_germ (hr : r ∈ Set.Ioc 0 1) (ρ δ) {a : PS n → ℂ} (ha : Continuous a) (z) :
    (fun h => avg ρ δ r a (symZoom ρ δ z h)) =ᶠ[𝓝 0]
      fun h => ∫ v in wide n, recentered ρ δ r a z v h := by
  have hc : Continuous (ratio ρ δ z) :=
    continuous_const.mul (continuous_brk.comp (symZoom_cd (k := 0)).continuous.snd)
  have hq : ratio ρ δ z 0 = 1 := by
    rw [ratio, symZoom_zero, inv_mul_cancel₀ (brk_pos _).ne']
  have hs (e : ℝ) : ∀ᶠ h in 𝓝 0, 1 / 2 ≤ shrink r e (ratio ρ δ z h) := by
    refine ((shrink_cd hr.1 e (ratio_pos ρ δ z 0)).continuousAt.comp hc.continuousAt).eventually
      (le_mem_nhds ?_)
    change _ < shrink r e (ratio ρ δ z 0)
    rw [shrink, hq, Real.one_rpow, mul_one]
    exact lt_of_lt_of_le (by norm_num) (one_le_inv₀ hr.1 |>.mpr hr.2)
  filter_upwards [hs (-δ), hs ρ, Metric.closedBall_mem_nhds (0 : PS n) (radius_pos n)]
    with h hs ht hh
  rw [avg_recenter hr.1 _ _ ha]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
  unfold recentered density
  dsimp only
  rw [kernel_vanish, mul_zero, zero_smul]
  intro hb
  apply hv
  rw [mem_wide]
  linarith only [box_bound hs ht hb, mem_closedBall_zero_iff.mp hh, norm_le_norm_sub_add v h,
    radius_pos n]

/-! ## Jets on the re-centered integral -/

lemma wide_norm {h : Hy (PS n)} (hh : Ev (h ∈ wide n)) : ‖h‖ ≲[b] 1 := by
  let hw : Ev (‖h‖ ≤ 4 * radius n) := hh.mono mem_wide.mp
  ugrow [hw]

lemma ratio_bound (hρ : ρ ≤ 1) (δ) (z : PS n) {h} (hh : h ∈ wide n) :
    ratio ρ δ z h ∈ Set.Icc (1/2) 2 := by
  rw [ratio, ← div_eq_inv_mul, symZoom, zoom]
  have h' := abs_le.mp (brk_shift_le hρ z.2 ((norm_snd_le h).trans (mem_wide.mp hh)))
  exact ⟨(le_div_iff₀ (brk_pos _)).mpr (by linarith),
    (div_le_iff₀ (brk_pos _)).mpr (by linarith)⟩

lemma ratio_jet (hρ : ρ ≤ 1) (δ) (z : Hy (PS n)) {h : Hy (PS n)}
    (hh : Ev (h ∈ wide n)) (k : ℕ) :
    JetAt b k 1 (ratio ρ δ z) h := by
  have hid : JetAt b k 1 (fun h => h) h := .id (wide_norm hh)
  have hf : JetAt b k (brk z.2) (fun h => (symZoom ρ δ z h).2) h := by
    exact (JetAt.const (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_brk _)))).add
      ((hid.snd.const_smul (brk_pow_mono z.2 hρ)).mono (by simp [Budget.Bound.refl]))
  have hs := brk_zoom_same (b := b) hρ δ z (hh.mono mem_wide.mp)
  exact ((jetAt_brk (hf.mono hs.2)).const_smul .rfl).mono (by ugrow [hs])

variable {a : Hy (PS n → ℂ)}

lemma recentered_jet (ha : RawSym b ρ' δ' m 0 a)
    (hρ : ρ ≤ 1) (δ) (hr : 0 < r) (z : Hy (PS n)) {v h : Hy (PS n)}
    (hv : Ev (v ∈ wide n)) (hh : Ev (h ∈ wide n)) (k : ℕ) :
    JetAt b k (brk z.2 ^ m) (recentered ρ δ r a z v) h := by
  have hden : JetAt b k 1 (density ρ δ r) (ratio ρ δ z h, v - h) := by
    refine .of_compact (isCompact_Icc (a := (1/2 : ℝ)) (b := 2) |>.prod
      (isCompact_closedBall 0 (8 * radius n))) (fun _ hx =>
        (density_cd hr ρ δ (lt_of_lt_of_le (by norm_num) hx.1.1)).of_le
          (WithTop.coe_le_coe.mpr le_top)) ?_
    filter_upwards [hv, hh] with i hv hh
    exact ⟨ratio_bound hρ δ z hh, mem_closedBall_zero_iff.mpr
      (by linarith [norm_sub_le v h, mem_wide.mp hv, mem_wide.mp hh])⟩
  have hj := ((ratio_jet hρ δ z hh k).prodMk
    ((JetAt.const (wide_norm hv)).sub (.id (wide_norm hh)))).comp_left hden (.const _)
  have hs := brk_zoom_same (b := b) hρ δ z (hv.mono mem_wide.mp)
  exact (hj.smul (.const (ha.val (symZoom ρ δ z v))) (.const _)).mono
    (.mul_left .rfl (brk_pow_same hs m).1)

public theorem avg_symbol (ha : RawSym b ρ' δ' m 0 a) (hρ : ρ ≤ 1) (δ)
    (hr : r ∈ Set.Ioc 0 1) :
    Symb b ρ δ m (avg ρ δ r a) where
  periodic _ := ha.per.mono fun h => per_avg h ρ δ r
  jetAt z _ k _ := by
    have hl : JetLoad b k (brk z.2 ^ m) (volume.restrict (wide n))
        (recentered ρ δ r a z) 0 := by
      refine (JetLoad.of_finite (s := wide n) (t := wide n) ?_ ?_ ?_ ?_
        (fun _ _ hv hh => recentered_jet ha hρ δ hr.1 z hv hh k)).mono (.mul_left (.const _) .rfl)
      · exact ha.continuous.mono fun hc => .of_forall fun h =>
          (recentered_cont hr.1 ρ δ hc z h).aestronglyMeasurable
      · exact .of_forall (Metric.closedBall_mem_nhds _ (mul_pos (by norm_num) (radius_pos _)))
      · exact .of_forall (ae_restrict_mem (wide_compact n).measurableSet)
      · exact .of_forall (isFiniteMeasure_restrict.mpr (wide_compact n).measure_lt_top.ne)
    exact hl.integral.congr (ha.continuous.mono fun hc => avg_germ hr ρ δ hc z)

public theorem raw_symbol (ha : RawSym b ρ' δ' m 0 a) (hρ : ρ ≤ 1) (δ N) :
    Symb b ρ δ m (raw ρ δ N a) := by
  refine (SymOn.sum_apply (s := Finset.Icc 1 N)
    (f := fun i => coeff N i • avg ρ δ (i / (N : ℝ)) a)
    (fun i hi => (avg_symbol ha hρ δ ?_).const_smul (coeff N i))).congr
      (.of_forall (funext fun _ => (raw_apply ..).symm))
  have h := Finset.mem_Icc.mp hi
  have hp : (0 : ℝ) < i := by exact_mod_cast h.1
  have hle : (i : ℝ) ≤ N := by exact_mod_cast h.2
  exact ⟨div_pos hp (hp.trans_le hle), (div_le_one (hp.trans_le hle)).mpr hle⟩

public theorem mollC_symbol (ha : RawSym b ρ' δ' m 0 a) (hρ : ρ ≤ 1) (δ N) :
    Symb b ρ δ m (mollC ρ δ N a) :=
  (((raw_symbol ha hρ δ N).add (raw_symbol ha.freq_neg_raw hρ δ N).freq_neg_raw).const_smul
    (2 : ℝ)⁻¹).congr (.of_forall (funext fun _ => (mollC_apply ..).symm))

variable {I J : Type} [Fintype I] [Fintype J]

public theorem moll_symbol {a : Hy (MSym n I J)} (ha : RawSym b ρ' δ' m 0 a)
    (hρ : ρ ≤ 1) (δ N) : Symb b ρ δ m (moll ρ δ N a) :=
  .matrix fun j i => mollC_symbol (ha.entry j i) hρ δ N

/-! ## A finite difference estimate -/

open fwdDiff

variable {N M : ℕ}

section
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {f : E → F} {x h : E} {R C : ℝ}

lemma step_le (hx : ‖x‖ + (M.succ : ℝ) * ‖h‖ ≤ R) :
    ‖x‖ + M * ‖h‖ ≤ R ∧ ‖x + h‖ + M * ‖h‖ ≤ R := by
  rw [Nat.cast_succ, add_mul, one_mul] at hx
  constructor <;> linarith only [hx, norm_add_le x h, norm_nonneg h]

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma fwd_fd (hf : ∀ y, ‖y‖ ≤ R → DifferentiableAt ℝ f y)
    (hx : ‖x‖ + M * ‖h‖ ≤ R) :
    HasFDerivAt (Δ_[h]^[M] f) (Δ_[h]^[M] (fderiv ℝ f) x) x := by
  induction M generalizing x with
  | zero => exact (hf x (by simpa using hx)).hasFDerivAt
  | succ M ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (((ih (step_le hx).2).comp x ((hasFDerivAt_id x).add_const h)).sub (ih (step_le hx).1))

lemma fwd_le (hN : N ≤ M)
    (hf : ∀ y, ‖y‖ ≤ R → ContDiffAt ℝ N f y ∧ jnorm N f y ≤ C)
    (hx : ‖x‖ + M * ‖h‖ ≤ R) :
    ‖Δ_[h]^[M] f x‖ ≤ 2 ^ (M - N) * C * ‖h‖ ^ N := by
  induction M generalizing F x N with
  | zero =>
    obtain rfl : N = 0 := Nat.eq_zero_of_le_zero hN
    simpa [jnorm_zero] using (hf x (by simpa using hx)).2
  | succ M ih =>
    rw [Function.iterate_succ_apply']
    cases N with
    | zero =>
      refine (norm_sub_le _ _).trans ((add_le_add (ih (Nat.zero_le _) hf (step_le hx).2)
        (ih (Nat.zero_le _) hf (step_le hx).1)).trans ?_)
      exact le_of_eq (by simp [pow_succ]; ring)
    | succ N =>
      rw [Nat.succ_sub_succ_eq_sub, pow_succ, ← mul_assoc]
      have hd := fun y hy => (hf y hy).1.differentiableAt (by simp)
      have hc := convex_closedBall (0 : E) (R - M * ‖h‖)
      have hb := fun y hy => And.intro ((hf y hy).1.fderiv_right (m := N) (by simp))
        (jnorm_fderiv_le.trans (hf y hy).2)
      refine (hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun y hy =>
          (fwd_fd hd ((le_sub_iff_add_le).mp (mem_closedBall_zero_iff.mp hy))).hasFDerivWithinAt)
        (fun y hy => ih (Nat.le_of_succ_le_succ hN) hb
          ((le_sub_iff_add_le).mp (mem_closedBall_zero_iff.mp hy)))
        ?_ ?_).trans ?_
      · exact mem_closedBall_zero_iff.mpr (le_sub_iff_add_le.mpr (step_le hx).1)
      · exact mem_closedBall_zero_iff.mpr (le_sub_iff_add_le.mpr (step_le hx).2)
      · rw [add_sub_cancel_left]

end

def residual (M : ℕ) (P : ℝ) (f : PS n → ℂ) : PS n → ℂ :=
  ∑ i ∈ Finset.range (M + 1), coeff M i • (fun h => f ((i / (M : ℝ) * P) • h))

lemma residual_eq (M : ℕ) (P : ℝ) (f : PS n → ℂ) (h) :
    residual M P f h = (-((-1 : ℝ)^M)) • Δ_[(P / M) • h]^[M] f 0 := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.smul_sum, residual, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : (-1 : ℝ) ^ M * (-1) ^ (M - i) = (-1) ^ i := by
    have hi := Finset.mem_range.mp hi
    rw [← pow_add, show M + (M - i) = i + 2 * (M - i) by omega, pow_add, pow_mul]
    simp
  rw [Pi.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, zero_add,
    ← Nat.cast_smul_eq_nsmul ℝ i, smul_smul, mul_div_left_comm, coeff]
  push_cast
  rw [neg_mul, ← mul_assoc, he, mul_comm P]

lemma residual_cont {P : ℝ} (hp : 0 ≤ P) {f : PS n → ℂ} (M)
    (hf : ContinuousOn f (Metric.closedBall 0 (P * radius n))) :
    ContinuousOn (residual M P f) (ball n) := by
  have he : residual M P f = fun h =>
      ∑ i ∈ Finset.range (M + 1), coeff M i • f ((i / (M : ℝ) * P) • h) :=
    funext fun _ => Finset.sum_apply ..
  rw [he]
  refine continuousOn_finsetSum _ fun i hi => ContinuousOn.const_smul
    (hf.comp ((continuous_id.const_smul (i / (M : ℝ) * P)).continuousOn) ?_) (coeff M i)
  have hle : i / (M : ℝ) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (by positivity)
  intro h hh
  change (i / (M : ℝ) * P) • h ∈ _
  refine mem_closedBall_zero_iff.mpr ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_of_le_one_left hp hle) (mem_closedBall_zero_iff.mp hh)
    (norm_nonneg _) hp

lemma residual_le (hN : N ≤ M) {P C : ℝ} (hp : 0 ≤ P) (hc : 0 ≤ C)
    {f : PS n → ℂ} (hf : ∀ y, ‖y‖ ≤ P * radius n → ContDiffAt ℝ N f y ∧ jnorm N f y ≤ C)
    {h} (hh : h ∈ ball n) :
    ‖residual M P f h‖ ≤ 2 ^ (M - N) * C * (P * radius n) ^ N := by
  rw [residual_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  have hR := mul_nonneg hp (radius_pos n).le
  have hlen : (M : ℝ) * ‖(P / M) • h‖ ≤ P * radius n := by
    rcases eq_or_ne M 0 with rfl|hm
    · simpa using hR
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc,
      mul_div_cancel₀ _ (by exact_mod_cast hm)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hh) hp
  refine (fwd_le hN hf (by simpa using hlen)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity))
  cases M with
  | zero => simpa using hR
  | succ M => exact (le_mul_of_one_le_left (norm_nonneg _) (by simp)).trans hlen

def meanCost (n : ℕ) : ℝ := ∫ y in ball n, ‖kernel n y‖

lemma mean_le {f : PS n → ℂ} (hf : ContinuousOn f (ball n)) {C : ℝ}
    (h : ∀ y ∈ ball n, ‖f y‖ ≤ C) : ‖mean n f‖ ≤ meanCost n * C := by
  rw [mean_eq hf, meanCost, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((kernel_cont.norm.mul continuous_const).continuousOn.integrableOn_compact (ball_compact n)) ?_
  filter_upwards [ae_restrict_mem (ball_compact n).measurableSet] with y hy
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h y hy) (norm_nonneg _)

/-! ## Residual formula -/

lemma raw_residual {P : ℝ} (M) {f a : PS n → ℂ} {z}
    (h : ∀ v, f (P • v) = a (symZoom ρ δ z v)) :
    raw ρ δ M a z - a z = mean n (residual M P f) := by
  have term (i : ℕ) :
      mean n (coeff M i • (fun v => f ((i / (M : ℝ) * P) • v))) =
        coeff M i • avg ρ δ (i / (M : ℝ)) a z := by
    rw [LinearMap.map_smul_of_tower, avg_apply]
    exact congrArg _ (congrArg _ (funext fun v => by rw [mul_comm _ P, mul_smul, h]))
  have he : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext; simp; omega
  rw [raw_apply, residual, map_sum, he]
  simp only [term]
  rw [Finset.sum_insert (by simp), avg_apply]
  simp [coeff, symZoom_zero, mean_const, sub_eq_neg_add]

/-! ## Error at high frequency -/

def gapScale (ε : ℝ) (z : PS n) := brk z.2 ^ (-ε)

lemma gap_pos (ε) (z : PS n) : 0 < gapScale ε z := Real.rpow_pos_of_pos (brk_pos _) _

lemma zoom_gap (ρ δ ε) (z v : PS n) :
    symZoom (ρ + ε) (δ - ε) z (gapScale ε z • v) = symZoom ρ δ z v := by
  simp only [symZoom, zoom, gapScale, Prod.smul_fst, Prod.smul_snd, smul_smul,
    ← Real.rpow_add (brk_pos _)]
  rw [show -(δ - ε) + -ε = -δ by abel, add_neg_cancel_right]

lemma gap_small (ε) (z y : PS n) (hy : ‖y‖ ≤ gapScale ε z * radius n) :
    ‖(gapScale ε z)⁻¹ • y‖ ≤ 4 * radius n := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (gap_pos ..))]
  exact ((inv_mul_le_iff₀ (gap_pos ..)).mpr hy).trans (by linarith only [radius_pos n])

public theorem jet_box_high {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (PS n → E)} {k : ℕ∞} (ha : HighJet b ρ δ m k a)
    {z y : Hy (PS n)} (hz : 1 ≺[b] brk z.2)
    (hs : brk (symZoom ρ δ z y).2 ≐[b] brk z.2) (hN : N ≤ k) :
    JetAt b N (brk z.2 ^ m) (fun v => a (symZoom ρ δ z v)) y := by
  have hp : 1 ≺[b] brk (symZoom ρ δ z y).2 := fun h => hz (hs.2.trans h)
  exact (ha.zoom_at (z := symZoom ρ δ z y) hp hN (.of_forall rfl)
    (brk_pow_same hs _).2 (brk_pow_same hs _).2).mono (brk_pow_same hs m).1

lemma gap_jet (ha : HighJet b (ρ + ε) (δ - ε) m N a)
    (hρ : ρ ≤ 1) {z y : Hy (PS n)} (hz : 1 ≺[b] brk z.2)
    (hy : Ev (‖y‖ ≤ gapScale ε z * radius n)) :
    JetAt b N (brk z.2 ^ m) (fun v => a (symZoom (ρ + ε) (δ - ε) z v)) y := by
  apply jet_box_high ha hz _ le_rfl
  have hs := brk_zoom_same (b := b) hρ δ z (hy.mono (gap_small ε z y))
  simpa only [← zoom_gap ρ δ ε, smul_inv_smul₀ (gap_pos ..).ne'] using hs

lemma raw_error (ha : HighJet b (ρ + ε) (δ - ε) m N a) (hρ : ρ ≤ 1) (hN : N ≤ M) :
    HighBd b (m - N * ε) (raw ρ δ M a - a) := by
  intro z hz
  let P : Hy ℝ := gapScale ε z
  let f : Hy (PS n → ℂ) := fun v => a (symZoom (ρ + ε) (δ - ε) z v)
  obtain ⟨C, hb, hc, hf⟩ := jetAt_uniform b (fun y => ‖y‖ ≤ P * radius n)
    (fun _ => N) (fun _ => brk z.2 ^ m) (fun _ => f) id
    (fun _ hy => gap_jet ha hρ hz hy)
  have hcst : meanCost n * (2 ^ (M - N) * (C * |brk z.2 ^ m|) * (P * radius n) ^ N)
      ≲[b] brk z.2 ^ (m - N * ε) := by
    simp only [P, gapScale, mul_pow, ← Real.rpow_mul_natCast (brk_pos _).le,
      show -ε * (N : ℝ) = -(N * ε) by ring]
    ugrow [hb, brk_ev z.2]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hcst
  filter_upwards [hc, hf] with i hc hf
  have hp : 0 ≤ P := (gap_pos ..).le
  rw [Pi.sub_apply, raw_residual (P := P) (f := f) M
    (fun v => congrArg a (zoom_gap ρ δ ε z v))]
  exact mean_le (residual_cont hp M (fun y hy =>
    (hf y (mem_closedBall_zero_iff.mp hy)).1.continuousAt.continuousWithinAt))
    (fun _ => residual_le hN hp (mul_nonneg hc.le (abs_nonneg _)) hf)

lemma refl_high {a : Hy (PS n → ℂ)} (ha : HighBd b m a) :
    HighBd b m (refl a) := by
  intro z hz
  simpa only [brk_neg, refl_apply] using ha (z.1, -z.2) (by simpa only [brk_neg])

public theorem mollC_error (ha : HighJet b ρ' δ' m N a) (hρ : ρ ≤ 1)
    (h₁ : ρ + ε ≤ ρ') (h₂ : δ' + ε ≤ δ) (hN : N ≤ M) :
    HighBd b (m - N * ε) (mollC ρ δ M a - a) := by
  have ha := ha.weaken h₁ (le_sub_iff_add_le.mpr h₂)
  have hx := refl_high (raw_error (a := refl a) ha.freq_neg_high hρ hN)
  refine (((raw_error ha hρ hN).add hx).const_smul (2 : ℝ)⁻¹).congr
    (.of_forall (funext fun z => ?_))
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, refl_apply, neg_neg,
    Prod.mk.eta, mollC_apply, Complex.real_smul]
  push_cast
  ring

public theorem moll_error {a : Hy (MSym n I J)} (ha : HighJet b ρ' δ' m N a) (hρ : ρ ≤ 1)
    (h₁ : ρ + ε ≤ ρ') (h₂ : δ' + ε ≤ δ) (hN : N ≤ M) :
    HighBd b (m - N * ε) (moll ρ δ M a - a) :=
  .matrix fun j i => mollC_error (ha.entry j i) hρ h₁ h₂ hN

end Moll

/-! ## Symbol interpolation -/

namespace SymOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy (PS n → E)}
variable {k j : ℕ} {l θ : ℝ}

/-- Trade derivatives for order by boxwise interpolation. -/
public theorem high_interp (ha : HighJet b ρ δ m k a) (hρ : ρ ≤ 1)
    (hv : HighBd b l a) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (hj : (j : ℝ) ≤ k * θ) :
    HighJet b ρ δ (l * (1-θ) + m * θ) j a := by
  refine .of_nat False.elim fun z hz => ?_
  have hR := mul_pos (by norm_num : (0:ℝ)<4) (Moll.radius_pos n)
  have hc := (InterpCone.of_closedBall (b := b)
    (.of_forall (Metric.mem_closedBall_self (x := (0 : PS n)) hR.le))).scale
      (D := 1) (by ugrow [hR])
  have hs (y : Hy (PS n)) (hy : Ev (y ∈ Metric.closedBall 0 (4 * Moll.radius n))) :=
    Moll.brk_zoom_same (b := b) hρ δ z (hy.mono mem_closedBall_zero_iff.mp)
  have hh := hc.jet_interp (.const k)
    (fun y hy => (hv (symZoom ρ δ z y) (fun h => hz ((hs y hy).2.trans h))).trans
      (brk_pow_same (hs y hy) l).1)
    (fun y hy => Moll.jet_box_high ha hz (hs y hy) le_rfl)
    (.of_forall h₀) (.of_forall h₁) (.of_forall hj)
  simpa only [Real.rpow_add (brk_pos _), Real.rpow_mul (brk_pos _).le,
    abs_of_pos (Real.rpow_pos_of_pos (brk_pos _) _)] using hh

public theorem high_half_gain {g : ℝ}
    (ha : HighJet b ρ δ m 2 a) (hρ : ρ ≤ 1) (hv : HighBd b (m-g) a) :
    HighJet b ρ δ (m - g/2) 1 a :=
  (high_interp (k := 2) (j := 1) (θ := 1/2) ha hρ hv
    (by norm_num) (by norm_num) (by norm_num)).cong_order (by ring)

private theorem phase_le (hr : ρ' + ε ≤ ρ) (hd : δ + ε ≤ δ') (t : List (PhaseDir n)) :
    phaseOrder ρ δ t + t.length * ε ≤ phaseOrder ρ' δ' t := by
  unfold phaseOrder
  induction t with
  | nil => simp
  | cons d t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    cases d
    · dsimp; linarith only [ih, hd]
    · dsimp; linarith only [ih, hr]

private theorem ratio_data (hj : j ≤ k) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ (j : ℝ) = k * θ := by
  refine ⟨(j : ℝ) / k, by positivity, div_le_one_of_le₀ (by exact_mod_cast hj)
    (by positivity), ?_⟩
  rcases k with _|k
  · simp [Nat.eq_zero_of_le_zero hj]
  · exact (mul_div_cancel₀ _ (by positivity)).symm

/-- Keep all derivatives, spending parameter margin times regularity. -/
public theorem high_trade (ha : HighJet b ρ δ m k a) (hρ : ρ ≤ 1)
    (hv : HighBd b l a) (hr : ρ' + ε ≤ ρ) (hd : δ + ε ≤ δ')
    (h : m ≤ l + k * ε) :
    HighJet b ρ' δ' l k a := by
  refine .of_pzs False.elim (fun _ hz _ hj => ha.cdAt hz hj) ?_
  intro z hz t ht
  obtain ⟨θ, h₀, h₁, he⟩ := ratio_data (show t.length ≤ k by exact_mod_cast ht)
  refine ((ha.high_interp hρ hv h₀ h₁ he.le).pzs_bound z hz t le_rfl).trans
    (brk_pow_mono z.2 ?_)
  have hp := phase_le hr hd t
  rw [he] at hp
  linarith only [hp, mul_le_mul_of_nonneg_right h h₀]

public theorem high_improve (ha : HighJet b ρ δ m ⊤ a) (hρ : ρ ≤ 1)
    (hv : HighBd b l a) (hr : ρ' < ρ) (hd : δ < δ') :
    HighJet b ρ' δ' l ⊤ a := by
  let e := min (ρ-ρ') (δ'-δ)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  refine top_of_nat fun j => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (max ((m-l) / e) j)
  obtain ⟨hk, hj⟩ := max_le_iff.mp hk.le
  exact ((ha.of_le le_top).high_trade (k := k) (ε := e) hρ hv
    (le_sub_iff_add_le'.mp (min_le_left ..))
    (le_sub_iff_add_le'.mp (min_le_right ..)) (by rwa [← sub_le_iff_le_add', ← div_le_iff₀ he])).of_le
      (by exact_mod_cast hj)

public theorem improve_params (ha : Symb b ρ δ m a) (hρ : ρ ≤ 1)
    (hv : HighBd b l a) (hr : ρ' < ρ) (hd : δ < δ') :
    Symb b ρ' δ' l a :=
  ha.change_high (ha.high.high_improve hρ hv hr hd)

public theorem high_improve_order (ha : HighJet b ρ δ m ⊤ a) (hρ : ρ ≤ 1)
    (hv : HighBd b l a) {s} (hs : l < s) :
    HighJet b ρ δ s ⊤ a := by
  rcases le_or_gt m s with h|h
  · exact ha.mono_order h
  let θ := (s-l)/(m-l)
  have hm : 0 < m-l := sub_pos.mpr (hs.trans h)
  have hp : 0 < θ := div_pos (sub_pos.mpr hs) hm
  have h₁ : θ ≤ 1 := (div_le_one hm).mpr (by gcongr)
  refine top_of_nat fun j => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (j / θ)
  exact ((ha.of_le le_top).high_interp hρ hv hp.le h₁ ((div_le_iff₀ hp).mp hk.le)).cong_order
    (by unfold θ; field_simp; ring)

public theorem improve_order (ha : Symb b ρ δ m a) (hρ : ρ ≤ 1)
    (hv : HighBd b l a) {s} (hs : l < s) :
    Symb b ρ δ s a :=
  ha.change_high (ha.high.high_improve_order hρ hv hs)

end SymOn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
