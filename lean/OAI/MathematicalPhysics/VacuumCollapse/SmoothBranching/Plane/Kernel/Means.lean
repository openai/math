module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelCircleAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SquareRoot

/-!
# Latitude circle means

Following the plane-integral model in CLK NMa. In the open wedge, two
time derivatives of the spherical ramp integral give a circle mean;
the latter continues to both edges (even square-root resolution).
We show this including finite differentiability and the exact
height-folded continuation `aloft`. We also show the symbol rule:
differentiate spatially by inserting a multiplier in angular space
and differentiating in time. First do this under the integral on a
further positive-part primitive, then differentiate back down; no
distributional differentiation needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

open MeasureTheory
local notation "π" => Real.pi

/-! ## Local polar frames -/

abbrev End3 := V 3 →L[ℝ] V 3

def pole : V 3 := tx 1 0

lemma pole_dot (x : V 3) : pole ⬝ᵥ x = x 0 := by
  simp [pole, dotProduct, Fin.sum_univ_succ]

lemma rad_pole : rad pole = 1 := by rw [rad_eq_one, pole_dot]; rfl

structure Axis (P : End3) (x : V 3) : Prop where
  ne : x ≠ 0
  pole : P pole = dir x
  ortho (a b : V 3) : P a ⬝ᵥ P b = a ⬝ᵥ b

def dotL : V 3 →L[ℝ] V 3 →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ)).toContinuousLinearMap

/-- Reflection exchanging two unit directions (input: their difference). -/
def mirror (v : V 3) : End3 :=
  .id ℝ _ - (2 / rad v ^ 2) •
    ContinuousLinearMap.smulRightL ℝ _ _ (dotL v) v

lemma mirror_cd {v : V 3} (hv : v ≠ 0) : ContDiffAt ℝ ∞ mirror v :=
  contDiffAt_const.sub <|
    (contDiffAt_const.div contDiff_sq_rad.contDiffAt
      (pow_ne_zero _ (rad_pos_iff.mpr hv).ne')).smul <|
        (contDiffAt_const.clm_apply dotL.contDiff.contDiffAt).clm_apply contDiffAt_id

lemma mirror_apply (v a : V 3) :
    mirror v a = a - (2 * (v ⬝ᵥ a) / rad v ^ 2) • v := by
  change a - (2 / rad v ^ 2) • (v ⬝ᵥ a) • v = _
  rw [smul_smul, div_mul_eq_mul_div]

lemma mirror_dot {v : V 3} (hv : v ≠ 0) (a b : V 3) :
    mirror v a ⬝ᵥ mirror v b = a ⬝ᵥ b := by
  have hr := (rad_pos_iff.mpr hv).ne'
  simp only [mirror_apply, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm a v, ← rad_sq]
  field_simp
  ring

lemma mirror_send {a b : V 3} (ha : rad a = 1) (hb : rad b = 1) (hne : a ≠ b) :
    mirror (a - b) a = b := by
  have e : 2 * ((a - b) ⬝ᵥ a) = rad (a - b) ^ 2 := by
    simp only [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_comm b a, rad_eq_one.mp ha,
      rad_eq_one.mp hb]
    ring
  have hr := (rad_pos_iff.mpr (sub_ne_zero.mpr hne)).ne'
  rw [mirror_apply, e, div_self (pow_ne_zero _ hr), one_smul, sub_sub_cancel]

lemma local_axis {x : V 3} (hx : x ≠ 0) :
    ∃ P : V 3 → End3, ContDiffAt ℝ ∞ P x ∧ ∀ᶠ y in 𝓝 x, Axis (P y) y := by
  let a := -dir x
  have ha : rad a = 1 := (rad_neg _).trans (rad_dir hx)
  have he : a ≠ dir x := neg_ne_self.mpr (dir_eq_zero.not.mpr hx)
  obtain ⟨L, hp, hl⟩ := Round.orthogonal_between rad_pole ha
  refine ⟨fun y => (mirror (a - dir y)).comp L.toContinuousLinearMap,
    ((mirror_cd (sub_ne_zero.mpr he)).comp x
      (contDiffAt_const.sub (contDiffAt_dir hx))).clm_comp contDiffAt_const, ?_⟩
  filter_upwards [eventually_ne_nhds hx,
    (differentiableAt_dir hx).continuousAt.eventually_ne he.symm] with y hy hn
  refine ⟨hy, ?_, fun b c => (mirror_dot (sub_ne_zero.mpr hn.symm) (L b) (L c)).trans (hl b c)⟩
  change mirror _ (L pole) = _
  rw [hp]
  exact mirror_send ha (rad_dir hy) hn.symm

namespace Axis
variable {P : End3} {x : V 3}

lemma maps (h : Axis P x) (u : V 3) : rad (P u) = rad u := congrArg Real.sqrt (h.ortho u u)

lemma dot (h : Axis P x) (u : V 3) :
    P u ⬝ᵥ x = rad x * u 0 := by
  calc
    _ = (rad x • (P Kernel.pole)) ⬝ᵥ P u := by rw [h.pole, rad_smul_dir, dotProduct_comm]
    _ = _ := by rw [smul_dotProduct, h.ortho, pole_dot]; rfl

lemma scale (h : Axis P x) {d : ℝ} (hd : 0 < d) : Axis P (d • x) :=
  ⟨smul_ne_zero hd.ne' h.ne, h.pole.trans (dir_smul hd x).symm, h.ortho⟩

end Axis

/-! ## Circle means -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def raw (B : V 3 → E) (p : (End3 × ℝ) × ℝ) : E :=
  (2 * π)⁻¹ • ∫ u : V 2, B (p.1.1 (tx p.1.2 (p.2 • u))) ∂roundArea 2

def mean (B : V 3 → E) (q : End3 × ℝ) : E :=
  Seeley.extend (SquareRoot.lift (raw B)) (q, 1 - q.2 ^ 2)

variable {P : End3} {x : V 3}
local notation "I" => Icc (-1 : ℝ) 1

omit [CompleteSpace E] in
lemma raw_even (B : V 3 → E) (q : End3 × ℝ) (t : ℝ) :
    raw B (q, -t) = raw B (q, t) := by
  have h : MeasurePreserving Neg.neg (roundArea 2) (roundArea 2) :=
    Round.orthogonal (-LinearMap.id) rad_neg
  unfold raw
  conv_rhs =>
    rw [← h.integral_comp (MeasurableEquiv.neg (V 2)).measurableEmbedding
      (fun u => B (q.1 (tx q.2 (t • u))))]
  simp only [neg_smul, smul_neg]

lemma nonneg {v} (hv : v ∈ I) : 0 ≤ 1 - v ^ 2 :=
  sub_nonneg.mpr <| (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr hv)

omit [CompleteSpace E] in
lemma mean_apply (B : V 3 → E) (P : End3) {v} (hv : v ∈ I) :
    mean B (P, v) =
      (2 * π)⁻¹ • ∫ u, B (P (Round.zoneMap (v, u))) ∂roundArea 2 := by
  unfold mean
  rw [Seeley.extend_nonneg (nonneg hv), SquareRoot.lift, raw_even, ← two_smul ℝ,
    smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  rfl

lemma mean_edge (B : V 3 → E) (h : Axis P x) {v : ℝ} (hv : |v| = 1) :
    mean B (P, v) = B (v • dir x) := by
  have eq (u) : Round.zoneMap (v, u) = v • pole := by
    change tx v (√(1 - v ^ 2) • u) = _
    rw [← sq_abs v, hv, one_pow, sub_self, Real.sqrt_zero, zero_smul,
      pole, ← tx_smul, mul_one, smul_zero]
  rw [mean_apply _ _ (abs_le.mp hv.le)]
  simp only [eq, map_smul, h.pole]
  rw [integral_const, Round.area_two_real, inv_smul_smul₀ (by positivity : 2 * π ≠ 0)]

@[expose] public def Angular (k : ℕ) (B : V 3 → E) : Prop :=
  ∀ n, rad n = 1 → ContDiffAt ℝ k B n

variable {k : ℕ} {B : V 3 → E}

omit [CompleteSpace E] in
public lemma Angular.lower {m} (h : Angular k B) (hm : m ≤ k) : Angular m B :=
  fun n hn => (h n hn).of_le (by exact_mod_cast hm)

omit [CompleteSpace E] in
lemma raw_pos (hb : Angular k B) (h : Axis P x) {v} (hv : v ∈ I) :
    ContDiffAt ℝ k (raw B) ((P, v), √(1 - v ^ 2)) := by
  refine (contDiffAt_const (c := (2 * π)⁻¹)).smul ?_
  rw [← Measure.restrict_eq_self_of_ae_mem
    (show {u | rad u = 1} ∈ ae (roundArea 2) from Round.ae_unit)]
  refine contDiffAt_setIntegral_compact (isCompact_rad_eq 1) ?_ (by simp)
  intro u hu
  have hu' : rad (P (Round.zoneMap (v, u))) = 1 := by
    rw [h.maps, Round.zoneMap_unit hv hu]
  exact (hb _ hu').comp (f := fun p => p.1.1.1 (tx p.1.1.2 (p.1.2 • p.2)))
    (((P, v), √(1 - v ^ 2)), u) (contDiffAt_fst.fst.fst.clm_apply
    (contDiffAt_fst.fst.snd.tx (contDiffAt_fst.snd.smul contDiffAt_snd)))

variable [Seeley.Theory]

lemma mean_cd (hb : Angular (2 * k) B) (h : Axis P x) {v} (hv : v ∈ I) :
    ContDiffAt ℝ k (mean B) (P, v) := by
  let t := 1 - v ^ 2
  have hp := raw_pos hb h hv
  have hm : ContDiffAt ℝ ↑(2 * k) (raw B) ((P, v), -√t) := by
    have hp' : ContDiffAt ℝ ↑(2 * k) (raw B) ((P, v), - -√t) := by rwa [neg_neg]
    refine (hp'.comp ((P, v), -√t)
      (contDiffAt_fst.prodMk contDiffAt_snd.neg)).congr_of_eventuallyEq ?_
    exact .of_forall (fun z => (raw_even B z.1 z.2).symm)
  have he : ContDiffAt ℝ k (Seeley.extend (SquareRoot.lift (raw B))) ((P, v), t) := by
    refine Seeley.contDiffAt_extend (WithTop.coe_le_coe.mpr le_top) ?_
    rw [Seeley.touch_nonneg (nonneg hv)]
    rintro _ rfl
    exact SquareRoot.resolve (nonneg hv) hp hm
  exact he.comp (f := fun q => (q, 1 - q.2 ^ 2)) (P, v)
    (contDiffAt_id.prodMk (contDiffAt_const.sub (contDiffAt_snd.pow 2)))

/-! ## Positive-part kernels as iterated primitives -/

@[expose] public def ell (z : V 4) (n : V 3) : ℝ :=
  z 0 - n ⬝ᵥ sp z

@[expose] public def power (p : ℕ) (B : V 3 → E) (z : V 4) : E :=
  (2 * π)⁻¹ • ∫ n, max (ell z n) 0 ^ p • B n ∂roundArea 3

omit [Seeley.Theory] [CompleteSpace E] in
public lemma power_one (B : V 3 → E) : power 1 B = ramp B := by
  funext z
  simp only [power, pow_one]
  rfl

omit [Seeley.Theory] in
public lemma ell_cont (z : V 4) : Continuous (ell z) := by
  unfold ell dotProduct
  fun_prop

omit [Seeley.Theory] [CompleteSpace E] in
public lemma Angular.integrable (hb : Angular k B) (p : ℕ) (z : V 4) :
    Integrable (fun n => max (ell z n) 0 ^ p • B n) (roundArea 3) :=
  Round.integrable ((((ell_cont z).max continuous_const).pow _).continuousOn.smul
    fun n hn => (hb n hn).continuousAt.continuousWithinAt)

omit [Seeley.Theory] [CompleteSpace E] in
lemma Axis.zone (h : Axis P x) {f : V 3 → E} (hf : Integrable f (roundArea 3)) :
    (∫ n, f n ∂roundArea 3) =
      ∫ v in I, ∫ u, f (P (Round.zoneMap (v, u))) ∂roundArea 2 := by
  have hm : MeasurePreserving P (roundArea 3) (roundArea 3) :=
    Round.orthogonal P.toLinearMap h.maps
  rw [integral_Icc_eq_integral_Ioo]
  refine Eq.trans ?_ (Round.integral_zone (hm.integrable_comp_of_integrable hf))
  simp only [Function.comp_apply]
  rw [← integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hf.1), hm.map_eq]

omit [Seeley.Theory] [CompleteSpace E] in
lemma power_zone (hb : Angular k B) {z} (h : Axis P (sp z)) {p : ℕ} (hp : p ≠ 0)
    (hv : z 0 / rad (sp z) ∈ I) :
    power p B z =
      ∫ v in (-1 : ℝ)..z 0 / rad (sp z), (z 0 - rad (sp z) * v) ^ p • mean B (P, v) := by
  let r := rad (sp z)
  let w := z 0 / r
  have hr : 0 < r := rad_pos_iff.mpr h.ne
  unfold power
  rw [h.zone (hb.integrable ..), ← integral_smul, intervalIntegral.integral_of_le hv.1,
    ← integral_Icc_eq_integral_Ioc]
  rw [show Icc (-1) w = Iic w ∩ I by
      exact Set.ext fun _ => ⟨fun a => ⟨a.2, a.1, a.2.trans hv.2⟩, fun a => ⟨a.2.1, a.1⟩⟩,
    ← Measure.restrict_restrict measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  refine setIntegral_congr_fun measurableSet_Icc (fun v hv' => ?_)
  have e (u : V 2) : ell z (P (Round.zoneMap (v, u))) = z 0 - r * v := by
    rw [ell, h.dot]
    rfl
  simp only [e]
  rw [integral_smul]
  by_cases hle : v ∈ Iic w
  · have hp' : r * v ≤ z 0 := by rw [mul_comm]; exact (le_div_iff₀ hr).mp hle
    rw [indicator_of_mem hle, max_eq_left (sub_nonneg.mpr hp'), mean_apply _ _ hv', smul_comm]
  · have hn : z 0 ≤ r * v := by
      rw [mul_comm]
      exact (div_le_iff₀ hr).mp (le_of_not_ge hle)
    rw [indicator_of_notMem hle, max_eq_right (sub_nonpos.mpr hn), zero_pow hp,
      zero_smul, smul_zero]

/- Variable upper limit, by affine substitution. -/

omit [Seeley.Theory] [CompleteSpace E] in
lemma var_cd {w : V 4 → ℝ} {f : V 4 → ℝ → E} {z}
    (hw : ContDiffAt ℝ k w z) (hz : w z ∈ I)
    (hf : ∀ v ∈ I, ContDiffAt ℝ k (Function.uncurry f) (z, v)) :
    ContDiffAt ℝ k (fun y => ∫ v in (-1 : ℝ)..w y, f y v) z := by
  let v (p : V 4 × ℝ) := (w p.1 + 1) * p.2 + -1
  have e (y) : (∫ t in (-1 : ℝ)..w y, f y t) =
      (w y + 1) • ∫ t in Icc (0 : ℝ) 1, f y (v (y, t)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    symm
    refine (intervalIntegral.smul_integral_comp_mul_add (f y) _ _).trans ?_
    simp
  simp_rw [e]
  refine (hw.add contDiffAt_const).smul ?_
  refine contDiffAt_setIntegral_compact isCompact_Icc ?_ (by simp)
  intro t ht
  have hv : v (z, t) ∈ I := by
    have hlo : 0 ≤ w z + 1 := by linarith only [hz.1]
    have hi := mul_le_mul_of_nonneg_left ht.2 hlo
    have lo := mul_nonneg hlo ht.1
    exact ⟨by dsimp only [v]; linarith only [lo],
      by dsimp only [v]; linarith only [hi, hz.2]⟩
  exact (hf _ hv).comp (f := fun p => (p.1, v p)) (z, t) <|
    contDiffAt_fst.prodMk ((((hw.comp (z, t) contDiffAt_fst).add contDiffAt_const).mul
      contDiffAt_snd).add contDiffAt_const)

omit [Seeley.Theory] in
lemma ratio {z : V 4} (hz : z ∈ closedWedge) : z 0 / rad (sp z) ∈ I := by
  apply abs_le.mp
  rw [abs_div, abs_of_pos hz.2, div_le_one hz.2]
  exact hz.1

public lemma Angular.power_cd (hb : Angular (2 * k) B) {z} (hz : z ∈ wedge)
    {p : ℕ} (hp : p ≠ 0) :
    ContDiffAt ℝ k (power p B) z := by
  have hx := rad_pos_iff.mp (wedge_closed hz).2
  obtain ⟨P, hP, h⟩ := local_axis hx
  have hr : ContDiffAt ℝ k (fun y => rad (sp y)) z :=
    (contDiffAt_rad hx).comp z contDiffAt_id.sp
  have ht : ContDiffAt ℝ k (fun y => y 0) z := contDiffAt_pi.mp contDiffAt_id 0
  refine (var_cd (f := fun y v => (y 0 - rad (sp y) * v) ^ p • mean B (P (sp y), v))
    (ht.div hr (wedge_closed hz).2.ne') (ratio (wedge_closed hz)) ?_).congr_of_eventuallyEq ?_
  · intro v hv
    have hpc : ContDiffAt ℝ k (fun s => P (sp s.1)) (z, v) :=
      (contDiffAt_infty.mp hP k).comp (z, v) contDiffAt_fst.sp
    exact (((ht.comp (z, v) contDiffAt_fst).sub
      ((hr.comp (z, v) contDiffAt_fst).mul contDiffAt_snd)).pow p).smul
        ((mean_cd hb h.self_of_nhds hv).comp (z, v) (hpc.prodMk contDiffAt_snd))
  · filter_upwards [(spCLM 3).continuous.continuousAt.eventually h,
      isOpen_wedge.mem_nhds hz] with y hP hy using power_zone hb hP hp (ratio (wedge_closed hy))

public lemma Angular.ramp_cd (hb : Angular (2 * k) B) {z} (hz : z ∈ wedge) :
    ContDiffAt ℝ k (ramp B) z :=
  power_one B ▸ hb.power_cd hz (p := 1) one_ne_zero

/-! ## Identify two time derivatives by FTC -/

local notation "J" => Ioo (-1 : ℝ) 1

section
omit [Seeley.Theory]
variable {r t : ℝ} {f : ℝ → E}

omit [CompleteSpace E] [NormedSpace ℝ E] in
lemma prim_int (hf : ContinuousOn f I) {a} (ha : a ∈ J) :
    IntervalIntegrable f volume (-1) a :=
  ContinuousOn.intervalIntegrable <| hf.mono <| by
    rw [uIcc_of_le ha.1.le]
    exact Icc_subset_Icc_right ha.2.le

lemma prim (hf : ContinuousOn f I) (ht : t / r ∈ J) :
    HasDerivAt (fun s => ∫ v in (-1 : ℝ)..s / r, f v) (r⁻¹ • f (t / r)) t := by
  have hc : ∀ x ∈ J, ContinuousAt f x := fun _ hx =>
    hf.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)
  have hd := intervalIntegral.integral_hasDerivAt_right (prim_int hf ht)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc _ ht) (hc _ ht)
  rw [← one_div]
  exact hd.scomp t ((hasDerivAt_id' t).div_const r)

lemma prim2 (hf : ContinuousOn f I) (hr : r ≠ 0) (ht : t / r ∈ J) :
    HasDerivAt (fun s => ∫ v in (-1 : ℝ)..s / r, (s - r * v) • f v)
      (∫ v in (-1 : ℝ)..t / r, f v) t := by
  have hg : ContinuousOn (fun v => (r * v) • f v) I :=
    (continuousOn_const.mul continuousOn_id).smul hf
  have d := ((hasDerivAt_id' t).smul (prim hf ht)).sub (prim hg ht)
  rw [mul_div_cancel₀ _ hr, smul_comm t r⁻¹, one_smul, add_sub_cancel_left] at d
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id'.div_const r).continuousAt.eventually
    (isOpen_Ioo.mem_nhds ht)] with s hs
  simp only [sub_smul, Pi.sub_apply]
  have hu : ContinuousOn (fun v => s • f v) I := continuousOn_const.smul hf
  rw [intervalIntegral.integral_sub (prim_int hu hs) (prim_int hg hs),
    intervalIntegral.integral_smul]
  rfl

lemma ratio_open {z : V 4} (hz : z ∈ wedge) : z 0 / rad (sp z) ∈ J := by
  apply abs_lt.mp
  rw [abs_div, abs_of_pos (wedge_closed hz).2, div_lt_one (wedge_closed hz).2]
  exact hz

end

lemma mean_cont (hb : Angular k B) (h : Axis P x) : ContinuousOn (fun v => mean B (P, v)) I :=
  fun v hv => ((mean_cd (k := 0) (hb.lower (by simp)) h hv).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma ramp_pd (hb : Angular 4 B) (h : Axis P x) {t} (hz : tx t x ∈ wedge) :
    pd 0 (ramp B) (tx t x) = ∫ v in (-1 : ℝ)..t / rad x, mean B (P, v) := by
  have hc : ContDiffAt ℝ 2 (ramp B) (tx t x) := hb.ramp_cd (k := 2) hz
  have ht : t / rad x ∈ J := by simpa using ratio_open hz
  refine (hasDerivAt_tx_left (hc.differentiableAt (by decide))).unique
    ((prim2 (mean_cont hb h) (rad_pos_iff.mpr h.ne).ne' ht).congr_of_eventuallyEq ?_)
  filter_upwards [(continuousAt_id.tx continuousAt_const).eventually
    (isOpen_wedge.mem_nhds hz)] with s hs
  have hP : Axis P (sp (tx s x)) := by rwa [sp_tx]
  simpa only [power_one, pow_one, tx_zero, sp_tx] using
    power_zone hb hP (p := 1) one_ne_zero (ratio (wedge_closed hs))

/-- CLK NMa: `L` in the wedge is exactly the circle integral.
See `mean_apply` for that integral in a local orthogonal frame. -/
lemma L_mean (hb : Angular 4 B) (h : Axis P x) {t} (hz : tx t x ∈ wedge) :
    L B (tx t x) = (rad x)⁻¹ • mean B (P, t / rad x) := by
  have hc : ContDiffAt ℝ 1 (pd 0 (ramp B)) (tx t x) :=
    (hb.ramp_cd (k := 2) hz).pd _ (by decide)
  have ht : t / rad x ∈ J := by simpa using ratio_open hz
  refine (hasDerivAt_tx_left (hc.differentiableAt one_ne_zero)).unique
    ((prim (mean_cont hb h) ht).congr_of_eventuallyEq ?_)
  filter_upwards [(continuousAt_id.tx continuousAt_const).eventually
    (isOpen_wedge.mem_nhds hz)] with s hs using ramp_pd hb h hs

lemma rim_mean (hb : Angular 4 B) (h : Axis P x) {v} (hv : v ∈ I) :
    rim B (x, v) = (rad x)⁻¹ • mean B (P, v) := by
  rw [rim]
  dsimp only
  have hr := rad_pos_iff.mpr h.ne
  split
  · next hv' =>
      have hz : tx (rad x * v) x ∈ wedge := by
        change |(tx _ x) 0| < rad (sp _)
        rw [tx_zero, abs_mul, abs_of_pos hr, sp_tx]
        exact mul_lt_of_lt_one_right hr hv'
      rw [L_mean hb h hz, mul_div_cancel_left₀ _ hr.ne']
  · next hv' =>
      rw [mean_edge B h ((abs_le.mpr hv).antisymm (not_lt.mp hv'))]
      rfl

/-! ## Continuation across the faces -/

section
variable {f : V 3 × ℝ → E} {q : V 3 × ℝ}

omit [Seeley.Theory] [CompleteSpace E] in
lemma unfold_eq (hq : q.2 ∈ I) : unfoldHeight f q = f q := by
  rw [unfoldHeight]
  split
  · rw [Seeley.extend_nonneg (by dsimp; linarith only [hq.1])]
    dsimp
    simp
  · rw [Seeley.extend_nonneg (by dsimp; linarith only [hq.2])]
    simp

omit [CompleteSpace E] in
lemma unfold_edge (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hf : ContDiffWithinAt ℝ k f (univ ×ˢ I) (x, s)) :
    ContDiffAt ℝ k (unfoldHeight f) (x, s) := by
  let F (y : V 3 × ℝ) := f (y.1, s * (1 - y.2))
  have hF : ContDiffWithinAt ℝ k F (univ ×ˢ Ici 0) (x, 0) := by
    have hh : ContDiffWithinAt ℝ k f (univ ×ˢ I) (x, s * (1 - 0)) := by simpa using hf
    refine hh.comp_of_preimage_mem_nhdsWithin (f := fun y => (y.1, s * (1 - y.2))) (x, 0)
      (contDiffWithinAt_fst.prodMk
        (contDiffWithinAt_const.mul (contDiffWithinAt_const.sub contDiffWithinAt_snd))) ?_
    have ht : ∀ᶠ p : V 3 × ℝ in 𝓝 (x, 0), p.2 ≤ 1 :=
      continuous_snd.continuousAt.eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds] with p hp ht
    have hn : 0 ≤ p.2 := hp.2
    exact ⟨trivial, show s * (1 - p.2) ∈ I by
      rcases hs with rfl|rfl <;> constructor <;> linarith only [hn, ht]⟩
  have he : ContDiffAt ℝ k (Seeley.extend F) (x, 1 - s * s) := by
    rw [show 1 - s * s = 0 by rcases hs with rfl|rfl <;> norm_num]
    refine Seeley.contDiffAt_extend (WithTop.coe_le_coe.mpr le_top) ?_
    rw [Seeley.touch_nonneg le_rfl]
    rintro _ rfl
    exact hF
  refine (he.comp (f := fun y => (y.1, 1 - s * y.2)) (x, s)
    (contDiffAt_fst.prodMk
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_snd)))).congr_of_eventuallyEq ?_
  have ht : ∀ᶠ p : V 3 × ℝ in 𝓝 (x, s), (if p.2 < 0 then (-1 : ℝ) else 1) = s := by
    have hd : ∀ᶠ t in 𝓝 s, (if t < 0 then (-1 : ℝ) else 1) = s := by
      rcases hs with rfl|rfl
      · filter_upwards [le_mem_nhds zero_lt_one] with t ht using ite_eq_right (not_lt.mpr ht)
      · filter_upwards [gt_mem_nhds (neg_neg_of_pos zero_lt_one)] with t ht using ite_eq_left ht
    exact (continuous_snd.continuousAt (x := (x, s))).eventually hd
  filter_upwards [ht] with p hp
  rw [unfoldHeight, hp]
  rfl

omit [CompleteSpace E] in
lemma unfold_cd {v} (hv : v ∈ I)
    (hf : ContDiffWithinAt ℝ k f (univ ×ˢ I) (x, v)) :
    ContDiffAt ℝ k (unfoldHeight f) (x, v) := by
  rcases hv.1.eq_or_lt with he|ha
  · exact unfold_edge _ (.inr he.symm) hf
  rcases hv.2.eq_or_lt with he|hb
  · exact unfold_edge _ (.inl he) hf
  have hm := Icc_mem_nhds ha hb
  exact (hf.contDiffAt (prod_mem_nhds univ_mem hm)).congr_of_eventuallyEq
    (((continuous_snd.continuousAt (x := (x, v))).eventually
      (eventually_mem_set.mpr hm)).mono fun _ => unfold_eq)

end

lemma rim_cd (hb : Angular (2 * k) B) (hk : 2 ≤ k) (hx : x ≠ 0) {v} (hv : v ∈ I) :
    ContDiffWithinAt ℝ k (rim B) (univ ×ˢ I) (x, v) := by
  obtain ⟨P, hP, h⟩ := local_axis hx
  have hc : ContDiffAt ℝ k
      (fun y => (rad y.1)⁻¹ • mean B (P y.1, y.2)) (x, v) :=
    (((contDiffAt_rad hx).inv (rad_pos_iff.mpr hx).ne').comp (x, v) contDiffAt_fst).smul
      ((mean_cd hb h.self_of_nhds hv).comp (x, v)
        (((contDiffAt_infty.mp hP k).comp (x, v) contDiffAt_fst).prodMk contDiffAt_snd))
  have he : Angular 4 B := hb.lower (by omega)
  refine hc.contDiffWithinAt.congr_of_eventuallyEq ?_ (rim_mean he h.self_of_nhds hv)
  filter_upwards [self_mem_nhdsWithin,
    (continuous_fst.continuousAt (x := (x, v))).continuousWithinAt.eventually h]
    with p hp h using rim_mean he h hp.2

public lemma Angular.aloft_cd (hb : Angular (2 * k) B) (hk : 2 ≤ k)
    {z} (hz : z ∈ closedWedge) :
    ContDiffAt ℝ k (aloft B) z := by
  have hx := rad_pos_iff.mp hz.2
  exact (unfold_cd (ratio hz) (rim_cd hb hk hx (ratio hz))).comp z
    (contDiffAt_id.sp.prodMk ((contDiffAt_pi.mp contDiffAt_id 0).div
      ((contDiffAt_rad hx).comp z contDiffAt_id.sp) hz.2.ne'))

omit [Seeley.Theory] [CompleteSpace E] in
public lemma aloft_wedge (B : V 3 → E) {z} (hz : z ∈ wedge) :
    aloft B z = L B z := by
  rw [aloft, unfold_eq (ratio (wedge_closed hz)), rim]
  dsimp only
  rw [ite_eq_left (abs_lt.mpr (ratio_open hz)), mul_div_cancel₀ _ (wedge_closed hz).2.ne', tx_sp]

omit [Seeley.Theory] [CompleteSpace E] in
public lemma aloft_edge (B : V 3 → E) {z} (hz : z ∈ closedWedge)
    (he : |z 0| = rad (sp z)) :
    aloft B z = (rad (sp z))⁻¹ • B ((z 0 / rad (sp z)) • dir (sp z)) := by
  have eq : |z 0 / rad (sp z)| = 1 := by
    rw [abs_div, he, abs_of_pos hz.2, div_self hz.2.ne']
  rw [aloft, unfold_eq (ratio hz), rim]
  dsimp only
  rw [ite_eq_right (not_lt.mpr eq.ge)]
  rfl

public lemma Angular.aloft_homog (hb : Angular 4 B) {z} (hz : z ∈ closedWedge)
    {d : ℝ} (hd : 0 < d) :
    d • aloft B (d • z) = aloft B z := by
  have hr : rad (sp (d • z)) = d * rad (sp z) := by
    rw [sp_smul, rad_smul, abs_of_pos hd]
  have he : (d • z) 0 / rad (sp (d • z)) = z 0 / rad (sp z) := by
    rw [hr]; exact mul_div_mul_left _ _ hd.ne'
  rw [aloft, aloft, he, unfold_eq (ratio hz), unfold_eq (ratio hz)]
  obtain ⟨P, -, hP⟩ := local_axis (rad_pos_iff.mp hz.2)
  have h := hP.self_of_nhds
  have h' : Axis (P (sp z)) (sp (d • z)) := h.scale hd
  rw [rim_mean hb h' (ratio hz), rim_mean hb h (ratio hz),
    hr, mul_inv, smul_smul, mul_inv_cancel_left₀ hd.ne']

/-! ## Linear naturality -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {C : V 3 → F}

public lemma Angular.map_aloft (hb : Angular 4 B) (hc : Angular 4 C)
    {z} (hz : z ∈ closedWedge) (T : E →L[ℝ] F) (he : ∀ n, rad n = 1 → T (B n) = C n) :
    T (aloft B z) = aloft C z := by
  obtain ⟨P, -, hP⟩ := local_axis (rad_pos_iff.mp hz.2)
  have h := hP.self_of_nhds
  have hv := ratio hz
  let v := z 0 / rad (sp z)
  let e (u) := P (sp z) (Round.zoneMap (v, u))
  have hu' {u} (hu : rad u = 1) : rad (e u) = 1 :=
    (h.maps _).trans (Round.zoneMap_unit hv hu)
  have hu : Continuous e :=
    (P (sp z)).continuous.comp (continuous_const.tx
      ((continuous_const (y := √(1 - v ^ 2))).smul continuous_id))
  have hi : Integrable (fun u => B (e u)) (roundArea 2) :=
    Round.integrable (fun u h =>
      ((hb _ (hu' h)).continuousAt.comp hu.continuousAt).continuousWithinAt)
  rw [aloft, aloft, unfold_eq hv, unfold_eq hv,
    rim_mean hb h hv, rim_mean hc h hv, mean_apply _ _ hv, mean_apply _ _ hv,
    map_smul, map_smul, ← T.integral_comp_comm hi]
  congr 1
  congr 1
  exact integral_congr_ae (Round.ae_unit.mono fun _ h => he _ (hu' h))

/-! ## Symbol differentiation -/

section
omit [Seeley.Theory]

@[expose] public def bump (p : ℕ) (t : ℝ) : ℝ := max t 0 ^ p

public lemma bump_deriv {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    HasDerivAt (bump (p + 1)) (↑(p + 1) * bump p t) t := by
  have hi (h : 0 ≤ t) :
      HasDerivWithinAt (bump (p + 1)) (↑(p + 1) * bump p t) (Ici 0) t := by
    have e (x : ℝ) (hx : 0 ≤ x) : bump (p + 1) x = x ^ (p + 1) := by rw [bump, max_eq_left hx]
    rw [bump, max_eq_left h]
    exact (hasDerivAt_pow (p + 1) t).hasDerivWithinAt.congr e (e t h)
  have lo (h : t ≤ 0) :
      HasDerivWithinAt (bump (p + 1)) (↑(p + 1) * bump p t) (Iic 0) t := by
    have e (x : ℝ) (hx : x ≤ 0) : bump (p + 1) x = 0 := by rw [bump, max_eq_right hx]; simp
    rw [bump, max_eq_right h, zero_pow hp, mul_zero]
    exact (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt.congr e (e t h)
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact (lo ht.le).hasDerivAt (Iic_mem_nhds ht)
  · exact ((lo ht.le).union (hi ht.ge)).hasDerivAt (by simp)
  · exact (hi ht.le).hasDerivAt (Ici_mem_nhds ht)

public lemma bump_cd (p : ℕ) : ContDiff ℝ p (bump (p + 1)) := by
  induction p with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (continuous_id.max continuous_const).pow _
  | succ p ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    have d := bump_deriv (Nat.succ_ne_zero p)
    refine ⟨fun t => (d t).differentiableAt, by simp, ?_⟩
    rw [show deriv (bump (p + 1 + 1)) = _ from funext (fun t => (d t).deriv)]
    exact contDiff_const.mul ih

@[expose] public def tilt (i : Fin 4) (B : V 3 → E) (n : V 3) : E :=
  ell (Pi.single i 1) n • B n

lemma ell_cd {k : ℕ∞ω} :
    ContDiff ℝ k (Function.uncurry ell) := by
  refine ((contDiff_pi.mp contDiff_fst) 0).sub ?_
  exact (dotL.contDiff.comp contDiff_snd).clm_apply contDiff_fst.sp

omit [CompleteSpace E] in
public lemma Angular.tilted (h : Angular k B) (i : Fin 4) : Angular k (tilt i B) :=
  fun n hn => (ell_cd.comp ((contDiff_const (c := Pi.single i 1)).prodMk
    contDiff_id)).contDiffAt.smul (h n hn)

omit [CompleteSpace E] in
public lemma tilt_time (B : V 3 → E) : tilt 0 B = B := by
  funext n
  simp [tilt, ell, sp_single_zero]

omit [CompleteSpace E] in
public lemma Angular.power_pd (hb : Angular 1 B) {p : ℕ} (hp : p ≠ 0) (i : Fin 4) :
    pd i (power (p + 1) B) = (↑(p + 1) : ℝ) • power p (tilt i B) := by
  funext z
  let K := {n : V 3 | rad n = 1}
  have rs : (roundArea 3).restrict K = roundArea 3 :=
    Measure.restrict_eq_self_of_ae_mem Round.ae_unit
  let f (v) (n) := bump (p + 1) (ell v n) • B n
  let g (v) := ∫ n in K, f v n ∂roundArea 3
  have hp' := (bump_cd p).of_le (show (1 : ℕ∞ω) ≤ p by exact_mod_cast Nat.pos_of_ne_zero hp)
  have hc : ∀ y ∈ K, ContDiffAt ℝ 1 (Function.uncurry f) (z, y) :=
    fun y hy => (hp'.comp ell_cd).contDiffAt.smul ((hb y hy).comp (z, y) contDiffAt_snd)
  have hg : DifferentiableAt ℝ g z :=
    (hasFDerivAt_setIntegral_compact (μ := roundArea 3) (isCompact_rad_eq _) hc).differentiableAt
  let e : V 4 := Pi.single i 1
  let a (t : ℝ) := z + t • e
  have ha : ContDiff ℝ 1 a := contDiff_const.add (contDiff_id.smul contDiff_const)
  have ha0 : a 0 = z := by simp [a]
  have da : HasDerivAt a e 0 := by
    simpa only [one_smul, a] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z)
  have dg : HasDerivAt (fun t => g (a t)) (pd i g z) 0 := by
    have hx : HasFDerivAt g (fderiv ℝ g z) (a 0) := ha0.symm ▸ hg.hasFDerivAt
    exact hx.comp_hasDerivAt _ da
  have d := hasDerivAt_setIntegral_compact (μ := roundArea 3)
    (f := fun t => f (a t)) (x := 0) (isCompact_rad_eq 1) (by
      intro y hy
      have hh : ContDiffAt ℝ 1 (Function.uncurry f) (a 0, y) := by rw [ha0]; exact hc y hy
      exact hh.comp (0, y) ((ha.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd))
  rw [show power (p + 1) B = (2 * π)⁻¹ • g by
    funext; rw [Pi.smul_apply]; unfold g; rw [rs]; rfl,
    pd_const_smul, dg.unique d, rs, Pi.smul_apply, power, smul_comm (↑(p + 1) : ℝ)]
  congr 1
  rw [← integral_smul]
  apply integral_congr_ae
  refine .of_forall (fun n => ?_)
  have ds : HasDerivAt (fun t => ell (a t) n) (ell e n) 0 := by
    have eq : (fun t => ell (a t) n) = fun t => ell z n + t * ell e n := by
      funext t
      simp only [a, ell, Pi.add_apply, Pi.smul_apply, sp_add, sp_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      ring
    rw [eq]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (ell e n)).const_add (ell z n))
  have df := ((bump_deriv hp _).comp 0 ds).smul_const (B n)
  exact df.deriv.trans (by
    dsimp only
    rw [ha0, tilt, smul_smul, smul_smul]
    rfl)

end

public lemma Angular.ramp_pd (hb : Angular 4 B) {z} (hz : z ∈ wedge) (i : Fin 4) :
    pd i (ramp B) z = pd 0 (ramp (tilt i B)) z := by
  have h : ContDiffAt ℝ 2 (power (1 + 1) B) z := hb.power_cd (k := 2) hz (by decide)
  have d := (hb.lower (by decide : 1 ≤ 4)).power_pd (p := 1) one_ne_zero
  have e := pd_comm h i 0
  rw [d, d, power_one, power_one, tilt_time, pd_const_smul, pd_const_smul] at e
  exact smul_right_injective _ (by norm_num : (↑(1 + 1 : ℕ) : ℝ) ≠ 0) e

public lemma Angular.aloft_pd_open (hb : Angular 6 B) {z} (hz : z ∈ wedge) (i : Fin 4) :
    pd i (aloft B) z = pd 0 (aloft (tilt i B)) z := by
  have he (C : V 3 → E) : aloft C =ᶠ[𝓝 z] L C :=
    Eventually.mono (isOpen_wedge.mem_nhds hz) fun _ => aloft_wedge C
  rw [(he B).pd_eq, (he _).pd_eq]
  have h : ContDiffAt ℝ 2 (pd 0 (ramp B)) z :=
    (hb.ramp_cd (k := 3) hz).pd _ (by decide)
  rw [L, pd_comm h]
  apply Filter.EventuallyEq.pd_eq
  filter_upwards [isOpen_wedge.mem_nhds hz] with y hy
  have hb4 := hb.lower (by decide : 4 ≤ 6)
  have c : ContDiffAt ℝ 2 (ramp B) y := hb4.ramp_cd (k := 2) hy
  rw [pd_comm c]
  exact Filter.EventuallyEq.pd_eq (Eventually.mono (isOpen_wedge.mem_nhds hy) fun _ h => hb4.ramp_pd h i)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Plane.Kernel
