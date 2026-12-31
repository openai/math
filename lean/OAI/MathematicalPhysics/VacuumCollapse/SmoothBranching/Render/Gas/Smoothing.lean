module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Ingredient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Smoothing.GasSobInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Avg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Uniformly local gas smoothing (V C1.4–5)

Use Energy to feed velocity averaging Slice on each dyadic strip:
localize the phase density to the spot, writing the streaming field
in the rescaled coordinates and dividing out a radial factor.
We get the low-order estimate of one twentieth power gain on
frequency bands. `Interpolate` then yields the full result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Smoothing

set_option autoImplicit false
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory Avg in
local instance : (volume : Measure Z).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  constructor

/-!
## Stripwise energy estimate for change in gas brightness

We work on rescaled compact strips. As in V.C1.5, change variables
along the flow in the Duhamel inequality: launching or forcing
within the last T steps costs a bounded factor; at the old endpoint
the exponential damping wins against volume distortion. This gives
an inequality for supremal energy, closeable at *finite* T.

Coordinate bookkeeping: in the terminal term reached backwards,
the natural new scale is the old one times exp(-T). Strip boundaries
in these scales needn't align exactly; use strips wide enough that
two such strips suffice to cover. All energy comparisons = ordinary
Lebesgue measure on the normalized strips.
-/

section Energy
open Filter Set MeasureTheory Gauge Ultra Cyl Damping Damping.Driver

open Real

private theorem det_cost {F : Pt →L[ℝ] Pt} {B : ℝ} (h : ‖F‖ ≤ B) :
    ENNReal.ofReal |F.det| ≤ ENNReal.ofReal (B ^ 7) := by
  have hb := (norm_nonneg _).trans h
  have hdim : Module.finrank ℝ Pt = 7 := by simp [Pt, V]
  rw [← hdim]
  apply (ENNReal.mul_le_mul_iff_left
    (Metric.isOpen_ball.measure_pos volume
      (show (Metric.ball (0 : Pt) 1).Nonempty from Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne).mp
  rw [← Measure.addHaar_closedBall volume 0 hb,
    ← Measure.addHaar_image_continuousLinearMap volume F]
  apply measure_mono
  rintro _ ⟨z, hz, rfl⟩
  simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at *
  exact (F.le_opNorm _).trans ((mul_le_mul h hz.le (norm_nonneg _) hb).trans_eq (mul_one _))

/-- Changing variables between compacta, for integrands restricted on the target. -/
private theorem pull {K L : Set Pt} (hk : IsCompact K) (hl : IsCompact L)
    {f : Pt → Pt} (hf : ContinuousOn f K)
    {g : Pt → Pt} (hi : LeftInvOn g f K)
    {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ x ∈ K, f x ∈ L → DifferentiableAt ℝ g (f x) ∧ ‖fderiv ℝ g (f x)‖ ≤ B)
    {u : Pt → ℝ} {r : ℝ} (hu : L2 (volume.restrict L) u r) :
    L2 (volume.restrict K) (fun x => L.indicator u (f x)) (√(B ^ 7) * r) := by
  let S := K ∩ f ⁻¹' L
  have hs : IsCompact S :=
    hk.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hk.isClosed hl.isClosed) inter_subset_left
  have hc := hf.mono (show S ⊆ K from inter_subset_left)
  have hm := hc.aemeasurable (μ := volume) hs.measurableSet
  have hmap : (volume.restrict S).map f ≤ ENNReal.ofReal (B ^ 7) • (volume.restrict L) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply_of_aemeasurable hm hA, Measure.restrict_apply' hs.measurableSet,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    let D := A ∩ f '' S
    have hD : MeasurableSet D := hA.inter (hs.image_of_continuousOn hc).measurableSet
    calc
      _ ≤ volume (g '' D) := measure_mono fun x hx =>
        ⟨f x, ⟨hx.1, x, hx.2, rfl⟩, hi hx.2.1⟩
      _ ≤ ∫⁻ y in D, ENNReal.ofReal |(fderiv ℝ g y).det| := by
        apply addHaar_image_le_lintegral_abs_det_fderiv volume hD
        rintro _ ⟨_, x, hx, rfl⟩
        exact (hg _ hx.1 hx.2).1.hasFDerivAt.hasFDerivWithinAt
      _ ≤ ∫⁻ _ in D, ENNReal.ofReal (B ^ 7) := by
        refine setLIntegral_mono measurable_const ?_
        rintro _ ⟨_, x, hx, rfl⟩
        exact det_cost (hg _ hx.1 hx.2).2
      _ ≤ _ := by
        rw [setLIntegral_const]
        apply mul_le_mul_right (measure_mono ?_) _
        rintro _ ⟨hy, x, hx, rfl⟩
        exact ⟨hy, hx.2⟩
  refine ((hu.lmap_scale (pow_nonneg hb _) hm hmap).lindicator hs.measurableSet).lrestrict.lcongr ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  classical
  simp [indicator, S, hx]

/-! ## Strip transitions -/

def shellP : Set (V 3) := {p | rad p ∈ Icc (1 / 4) 2}
def stripX (W : ℝ) : Set (V 4) := {x | rad x ∈ Icc (exp (-W)) (exp W)}
def strip (W : ℝ) : Set Pt := stripX W ×ˢ shellP

theorem kshellP : IsCompact shellP :=
  (isCompact_rad_le 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)

theorem kstripX (W : ℝ) : IsCompact (stripX W) :=
  (isCompact_rad_le _).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)

theorem kstrip (W : ℝ) : IsCompact (strip W) := (kstripX W).prod kshellP

variable {W W' : ℝ} {x : V 4} {p : V 3} {z : Pt}

theorem ne_stripX (h : x ∈ stripX W) : x ≠ 0 :=
  rad_pos_iff.mp ((exp_pos _).trans_le h.1)
theorem ne_shellP (h : p ∈ shellP) : p ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1)
theorem sh (h : z ∈ strip W) : z ∈ Driver.shell := ⟨ne_stripX h.1, h.2⟩
theorem sd (h : z ∈ Driver.shell) : z ∈ domain := ⟨h.1, ne_shellP h.2⟩

theorem stripX_iff (h : x ≠ 0) : x ∈ stripX W ↔ |ell x| ≤ W := by
  simp only [stripX, mem_ofPred_eq, mem_Icc, ← exp_ell h, exp_le_exp, abs_le]

def scl (a : ℝ) := scale (exp a)

theorem scl_sh (a : ℝ) (h : z ∈ Driver.shell) : scl a z ∈ Driver.shell :=
  ⟨smul_ne_zero (exp_pos _).ne' h.1, h.2⟩

theorem ell_scl (a : ℝ) (h : z ∈ Driver.shell) : ell (scl a z).1 = a + ell z.1 := by
  apply exp_injective
  rw [exp_ell (scl_sh a h).1, exp_add, exp_ell h.1]
  simp only [scl, scale_apply, rad_smul, abs_of_pos (exp_pos _)]

theorem scl_add (a b : ℝ) (z : Pt) : scl (a + b) z = scl a (scl b z) := by
  simp [scl, scale_apply, exp_add, mul_smul]
@[simp] theorem scl_zero (z : Pt) : scl 0 z = z := by simp [scl, scale_apply]

theorem norm_scl {a : ℝ} (ha : |a| ≤ W) : ‖scl a‖ ≤ exp W :=
  (scl a).opNorm_le_bound (exp_pos _).le fun z => by
    rw [scl, scale_apply, Prod.norm_def]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact max_le
      (mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans ha)) (norm_fst_le _) (norm_nonneg _) (exp_pos _).le)
      ((norm_snd_le _).trans (le_mul_of_one_le_left (norm_nonneg _)
        (one_le_exp_iff.mpr ((abs_nonneg _).trans ha))))

structure Current (g : Tensor) (C D : ℝ) : Prop where
  c : 0 < C
  ready : driver.Ready g
  control : driver.Control g C
  slow : driver.Slow g 8 D

def cross (g : Tensor) (a b t : ℝ) (z : Pt) :=
  scl (-b) (driver.flow g t (scl a z))

def fee (W W' D T : ℝ) := exp (7 / 2 * (W + (D + T / 13) + W'))

namespace Current

variable {g : Tensor} {C D : ℝ} (H : Current g C D)
include H

theorem flow (t : ℝ) (h : z ∈ Driver.shell) : driver.flow g t z ∈ Driver.shell :=
  ⟨(H.ready.flow_mem (sd h) t).1, by rw [mem_ofPred_eq, H.ready.flow_rad (sd h)]; exact h.2⟩
theorem through (a b t : ℝ) (h : z ∈ Driver.shell) : cross g a b t z ∈ Driver.shell :=
  scl_sh _ (H.flow _ (scl_sh _ h))

theorem log (a b t : ℝ) (h : z ∈ Driver.shell) :
    ell (cross g a b t z).1 = driver.radialChange g t (scl a z) + ell z.1 + a - b := by
  rw [cross, ell_scl _ (H.flow _ (scl_sh _ h)), radialChange, ell_scl a h]
  ring

theorem diff (t : ℝ) (h : z ∈ Driver.shell) :
    DifferentiableAt ℝ (Function.uncurry (driver.flow g)) (t, z) :=
  (H.ready.cd_flow (k := 1) H.ready.cd _ (sd h) t).differentiableAt (by simp)

theorem deriv (a b t : ℝ) (h : z ∈ Driver.shell) :
    HasFDerivAt (cross g a b t)
      (scl (ell (cross g a b t z).1) ∘L driver.cylD g t (scl a z) ∘L scl (-ell z.1)) z := by
  have hf : DifferentiableAt ℝ (driver.flow g t) (scl a z) :=
    (H.diff t (scl_sh _ h)).comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
  refine HasFDerivAt.congr_fderiv
    ((scl (-b)).hasFDerivAt.comp z (hf.hasFDerivAt.comp z (scl a).hasFDerivAt)) (Eq.symm ?_)
  have hs := scl_sh a h
  have he := H.flow t hs
  rw [cylD, cross, ell_scl _ he,
    show scale (rad (driver.flow g t (scl a z)).1)⁻¹ = scl (-ell (driver.flow g t (scl a z)).1) by
      symm; rw [scl, exp_neg, exp_ell he.1],
    show scale (rad (scl a z).1) = scl (a + ell z.1) by
      symm; rw [scl, ← ell_scl a h, exp_ell hs.1]]
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.comp_apply, ← scl_add, add_neg_cancel_right]

/-- L² pullback between any strips within the shell. The integrand
is restricted down in one chart, pulled along the flow from another. -/
theorem carry {t T : ℝ} (ht : |t| ≤ T) (a b : ℝ) {u : Pt → ℝ} {r : ℝ}
    (hu : L2 (volume.restrict (strip W')) u r) :
    L2 (volume.restrict (strip W))
      (fun z => (strip W').indicator u (cross g a b t z))
      (fee W W' D T * r) := by
  have hf : ContinuousOn (cross g a b t) (strip W) :=
    fun _ hz => (H.deriv a b t (sh hz)).continuousAt.continuousWithinAt
  have hi : LeftInvOn (cross g b a (-t)) (cross g a b t) (strip W) := by
    intro z hz
    have hs := sd (scl_sh a (sh hz))
    rw [cross, cross, ← scl_add b, add_neg_cancel, scl_zero, ← H.ready.flow_add hs,
      neg_add_cancel, H.ready.flow_zero hs, ← scl_add, neg_add_cancel, scl_zero]
  let B := W + (D + T / 13) + W'
  have heq : fee W W' D T = √(exp B ^ 7) := by
    rw [← sqrt_sq (show 0 ≤ fee W W' D T from (exp_pos _).le)]
    congr 1
    rw [fee, ← exp_nat_mul, ← exp_nat_mul]
    congr 1
    unfold B; ring
  rw [heq]
  refine pull (kstrip _) (kstrip _) hf hi (exp_pos _).le ?_ hu
  intro z hz hy
  have he := H.deriv b a (-t) (sh hy)
  refine ⟨he.differentiableAt, ?_⟩
  rw [he.fderiv, hi hz]
  unfold B
  rw [add_assoc, exp_add, exp_add (D + T / 13)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    (norm_scl ((stripX_iff (sh hz).1).mp hz.1)) ?_ (norm_nonneg _) (exp_pos _).le)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    ((H.slow.flow (scl_sh b (sh hy)) (-t)).trans ?_) (norm_scl ?_) (norm_nonneg _) (exp_pos _).le)
  · rw [exp_le_exp, abs_neg]
    norm_num; gcongr
  · rw [abs_neg]
    exact (stripX_iff (sh hy).1).mp hy.1

end Current

def StripBound (W : ℝ) (u : Pt → ℝ) (r : ℝ) : Prop :=
  ∀ a, L2 (volume.restrict (strip W)) (u ∘ scl a) r

/-! ## The two Duhamel terms -/

def old (g : Tensor) (u : Pt → ℝ) (σ T : ℝ) (z : Pt) : ℝ :=
  let t := -σ * T
  let y := driver.flow g t z
  if 0 ≤ σ * y.1 0 then |u y| / driver.J g t z else 0

def discount (C D T : ℝ) := exp (D + 4 * T / 13 + 2 * (C - T))

namespace Current

variable {g : Tensor} {C D σ T : ℝ} (H : Current g C D)
include H

theorem inward (hz : z ∈ Driver.shell) (hσ : |σ| = 1) (ht : 0 < T)
    (he : 0 ≤ σ * (driver.flow g (-σ * T) z).1 0) :
    |driver.radialChange g (-σ * T) z + T| ≤ C ∧
    (driver.J g (-σ * T) z)⁻¹ ≤ discount C D T := by
  have ha : |-σ * T| = T := by rw [abs_mul, abs_neg, hσ, one_mul, abs_of_pos ht]
  have hs := sd hz
  have hy := H.control.outward (sd (H.flow (-σ * T) hz)) (-(-σ * T))
    (by rw [show -(-σ * T) = T * σ by ring, mul_assoc]; exact mul_nonneg ht.le he)
  rw [radialChange, ← H.ready.flow_add hs, neg_add_cancel, H.ready.flow_zero hs, abs_neg, ha] at hy
  have hx : |driver.radialChange g (-σ * T) z + T| ≤ C := by
    rw [radialChange, ← abs_neg]
    convert hy using 2
    ring
  refine ⟨hx, ?_⟩
  have hu := (abs_le.mp (H.slow.J hz (-σ * T))).1
  rw [ha] at hu
  norm_num only at hu
  rw [discount, ← log_le_iff_le_exp (inv_pos.mpr (H.ready.J_pos hs _)), log_inv]
  linarith only [hu, (abs_le.mp hx).2]

theorem old_bound {u : Pt → ℝ} {r : ℝ}
    (hw : 2 * C ≤ W) (hu : StripBound W u r) (hσ : |σ| = 1) (ht : 0 < T) :
    StripBound W (old g u σ T)
      (discount C D T * ((fee W W D T * r) + (fee W W D T * r))) := by
  intro a
  let t := -σ * T
  have ha : |t| ≤ T := by simp [t, abs_mul, hσ, abs_of_pos ht]
  let v := fun b z => (strip W).indicator (u ∘ scl b) (cross g a b t z)
  have hb (b : ℝ) : L2 (volume.restrict (strip W)) (v b) (fee W W D T * r) :=
    H.carry ha a b (hu b)
  have hp : 0 ≤ discount C D T := (exp_pos _).le
  refine ((hb (a - T - C)).lnorm.ladd (hb (a - T + C)).lnorm).lscale_ae hp ?_
  filter_upwards [ae_restrict_mem (kstrip _).measurableSet] with z hz
  simp only [Function.comp_apply, old]
  split
  case isFalse => rw [norm_zero]; positivity
  rename_i he
  have hs := sh hz
  have hd := scl_sh a hs
  obtain ⟨hl, hj⟩ := H.inward hd hσ ht he
  rw [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (abs_nonneg _) (H.ready.J_pos (sd hd) _).le), div_eq_mul_inv, mul_comm]
  refine mul_le_mul hj ?_ (abs_nonneg _) hp
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hy (b : ℝ) (hh : |driver.radialChange g t (scl a z) + ell z.1 + a - b| ≤ W) :
      ‖v b z‖ = |u (driver.flow g t (scl a z))| := by
    rw [← H.log a b t hs] at hh
    have hx := H.through a b t hs
    have hm : cross g a b t z ∈ strip W := ⟨(stripX_iff hx.1).mpr hh, hx.2⟩
    unfold v
    rw [indicator_of_mem hm, Function.comp_apply, cross, ← scl_add, add_neg_cancel, scl_zero, Real.norm_eq_abs]
  have hzl := (stripX_iff hs.1).mp hz.1
  change |driver.radialChange g t (scl a z) + T| ≤ C at hl
  rw [abs_le] at hl hzl
  rcases le_total (ell z.1) 0 with hn|hn
  · rw [hy (a - T - C) (by rw [abs_le]; constructor <;> linarith only [hl, hzl, hn, hw])]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [hy (a - T + C) (by rw [abs_le]; constructor <;> linarith only [hl, hzl, hn, hw])]
    exact le_add_of_nonneg_left (norm_nonneg _)

end Current

/-- Integration in the second variable in L². -/
theorem marginal {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [IsFiniteMeasure ν]
    {u : α × β → E} {r : ℝ} (h : L2 (μ.prod ν) u r) :
    L2 μ (fun x => ∫ y, u (x, y) ∂ν) (√(ν.real univ) * r) := by
  obtain ⟨b, hb, ha⟩ := h.lslice
  refine hb.lscale_ae (sqrt_nonneg _) ?_
  filter_upwards [ha] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.lnonneg]
  exact hx.lto1.lintegral

def force (g : Tensor) (u : Pt → ℝ) (σ T : ℝ) (z : Pt) :=
  ∫ t in Ioc (0 : ℝ) T, u (driver.flow g (-σ * t) z)

theorem Current.force_bound {g : Tensor} {C D σ T r : ℝ} (H : Current g C D) {u : Pt → ℝ}
    (hc : ContinuousOn u Driver.shell) (hu : StripBound (W + C * T) u r)
    (hσ : |σ| = 1) (ht : 0 < T) :
    StripBound W (force g u σ T) (T * (fee W (W + C * T) D T * r)) := by
  intro a
  let f (p : ℝ × Pt) := u (driver.flow g (-σ * p.1) (scl a p.2))
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let ν := volume.restrict (strip W)
  have hm : AEStronglyMeasurable f (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable
      (hc.comp (s := Ioc 0 T ×ˢ strip W) (f := fun p : ℝ × Pt => driver.flow g (-σ * p.1) (scl a p.2)) ?_
        (fun p hp => H.flow _ (scl_sh _ (sh hp.2)))) (measurableSet_Ioc.prod (kstrip _).measurableSet)
    intro p hp
    exact ((H.diff (-σ * p.1) (scl_sh a (sh hp.2))).continuousAt.comp
      (f := fun p : ℝ × Pt => (-σ * p.1, scl a p.2))
      ((continuousAt_const.mul continuousAt_fst).prodMk
      ((scl a).continuous.continuousAt.comp continuousAt_snd))).continuousWithinAt
  have hf : L2 (μ.prod ν) f (√(μ.real univ) * (fee W (W + C * T) D T * r)) := by
    refine ball.luniform hm (mul_nonneg (exp_pos _).le (hu a).lnonneg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t htt
    have hs : |-σ * t| ≤ T := by simpa [abs_mul, hσ, abs_of_pos htt.1] using htt.2
    refine (H.carry hs a a (hu a)).lcongr ?_
    filter_upwards [ae_restrict_mem (kstrip _).measurableSet] with z hz
    have hd := sh hz
    have hy := H.through a a (-σ * t) hd
    have hx : cross g a a (-σ * t) z ∈ strip (W + C * T) := by
      refine ⟨(stripX_iff hy.1).mpr ?_, hy.2⟩
      rw [H.log _ _ _ hd, add_sub_cancel_right, add_comm]
      exact (abs_add_le _ _).trans (add_le_add ((stripX_iff hd.1).mp hz.1)
        ((H.control.radial (sd (scl_sh _ hd)) _).trans
          (mul_le_mul_of_nonneg_left hs H.c.le)))
    rw [indicator_of_mem hx, Function.comp_apply, cross, ← scl_add, add_neg_cancel, scl_zero]
  have hb := marginal hf.lswap
  have hμ : μ.real univ = T := by simp [μ, ht.le]
  rw [← mul_assoc, hμ, mul_self_sqrt ht.le] at hb
  exact hb

def mass (W : ℝ) := √((volume.restrict (strip W)).real univ)

local instance (W : ℝ) : IsFiniteMeasure (volume.restrict (strip W)) :=
  isFiniteMeasure_restrict.mpr (kstrip W).measure_lt_top.ne

theorem StripBound.of_sup {u : Pt → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ Driver.shell, |u z| ≤ r) : StripBound W u (mass W * r) := by
  intro a
  exact ball.lbound hr ((ae_restrict_mem (kstrip W).measurableSet).mono
    (fun _ hz => h _ (scl_sh a (sh hz))))

theorem StripBound.absorb {u : Pt → ℝ} {r b : ℝ} (hb : StripBound W u b)
    (step : ∀ x, StripBound W u x → StripBound W u (r + x / 2)) :
    StripBound W u (2 * r) := by
  let s := {x | StripBound W u x}
  have hm : StripBound W u (sInf s) := by
    intro a
    refine ball.lclosed fun t ht => ?_
    obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt (show s.Nonempty from ⟨_, hb⟩) ht
    exact (hx a).lmono hxt.le
  have h : sInf s ≤ r + sInf s / 2 := csInf_le
    (show BddBelow s from ⟨0, fun x hx => (hx 0).lnonneg⟩) (step _ hm)
  intro a
  exact (hm a).lmono (by linarith only [h])

/-! ## Absorption -/

theorem pick_time (C D W : ℝ) :
    ∃ T : ℝ, 0 < T ∧ discount C D T * fee W W D T ≤ 1 / 8 := by
  set b := D + 2 * C + 7 / 2 * (W + D + W) - log (1 / 8) with he
  refine ⟨|b| + 1, by positivity, ?_⟩
  rw [discount, fee, ← exp_add, ← le_log_iff_exp_le (by norm_num : (0 : ℝ) < 1 / 8)]
  linarith only [le_abs_self b, abs_nonneg b, he]

def source (f : Tensor) (z : Pt) := cnorm 1 f z.1
def cost (C D W T A B : ℝ) :=
  2 * (2 * A * (mass W + T * fee W (W + C * T) D T * B))

open EAlg

theorem absorb {d d' : Seed} {C D A B T r : ℝ} {K : Set (Mat 4 4)}
    {u : Pt → ℝ} {F : Pt → Ten ℝ} (H : Current d'.1 C D)
    (hw : 2 * C ≤ W) (ht : 0 < T) (hd : discount C D T * fee W W D T ≤ 1 / 8) (ha : 0 ≤ A)
    (hs : StripBound (W + C * T) (source (d'.1 - d.1)) (B * r))
    (hp : phaseGauge 1 0 (d'.2 - d.2) r)
    (h : Ingredient d d' T K A u F) :
    StripBound W u (cost C D W T A B * r) := by
  rw [cost, mul_assoc]
  refine (StripBound.of_sup ha h.bound_U).absorb ?_
  intro x hx a
  let μ := volume.restrict (strip W)
  let g := d'.1
  let f := source (g - d.1)
  let v σ z := A * (r + force g f σ T z) + old g u σ T z
  have hv (σ : ℝ) (hσ : |σ| = 1) :
      L2 μ (v σ ∘ scl a) (A * (mass W * r + T * (fee W (W + C * T) D T * (B * r))) +
        discount C D T * (fee W W D T * x + fee W W D T * x)) := by
    have hc : ContinuousOn f Driver.shell :=
      h.cont.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hr := phaseGauge_valid.nonneg hp
    have hb : L2 μ (fun _ => r) (mass W * r) :=
      ball.lbound hr (.of_forall (fun _ => (abs_of_nonneg hr).le))
    have he := hb.ladd (H.force_bound hc hs hσ ht a)
    exact (he.lscale (g := fun z => A * (r + force g f σ T (scl a z))) ha
      (fun _ => by rw [norm_mul, Real.norm_eq_abs A, abs_of_nonneg ha]; rfl)).ladd
      (H.old_bound hw hx hσ ht a)
  refine ((hv 1 (by simp)).lpair_ae (hv (-1) (by simp)) ?_).lmono ?_
  swap
  · linarith only [mul_le_mul_of_nonneg_right hd (hx a).lnonneg]
  filter_upwards [ae_restrict_mem (kstrip W).measurableSet] with z hz
  have e (σ : ℝ) (hσ : |σ| = 1) (he : 0 ≤ σ * (scl a z).1 0) :
      ‖u (scl a z)‖ ≤ ‖v σ (scl a z)‖ :=
    (h.duhamel σ hσ r hp _ (scl_sh a (sh hz)) he).trans (le_abs_self _)
  rcases le_total 0 ((scl a z).1 0) with he|he
  · exact (e 1 (by simp) (by simpa)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (e (-1) (by simp) (by simpa)).trans (le_add_of_nonneg_left (norm_nonneg _))

/-! ## Application with hLoc input -/

open Micro
variable [DilationAPI]

theorem source_bound (W : ℝ) :
    ∃ B : ℝ, ∀ {f : Tensor} {r}, IsCd ↑(1 : ℕ) f → loc (sob 1) f r →
      StripBound W (source f) (B * r) := by
  let ν := volume.restrict shellP
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr kshellP.measure_lt_top.ne
  obtain ⟨C, hc, hC⟩ := dilate_loc_bound (n := 4) (E := Ten ℝ) 1
  obtain ⟨D, hd, hD⟩ := cnorm_loc_bound (Ten ℝ) (kstripX W) (fun hx => ne_stripX hx rfl) 1
  refine ⟨√(ν.real univ) * (D * C), ?_⟩
  intro f r hf hr a
  let t := exp a
  have ht : 0 < t := exp_pos a
  let u := fun x => f (t • x)
  have hu : IsCd ↑(1 : ℕ) u := by
    refine ⟨by rw [show u 0 = f (t • 0) from rfl, smul_zero, hf.at_zero], fun {x} hx => ?_⟩
    exact (hf.contDiffAt (smul_ne_zero ht.ne' hx)).comp x
      ((contDiffAt_const (c := t)).smul (contDiffAt_id (x := x)))
  have hL := hC (loc_ball.mp hr) ht
  have hb : L2 (volume.restrict (stripX W)) (cnorm 1 u) (D * (C * r)) := by
    have hsq : ContinuousOn (fun x => cnorm 1 u x ^ 2) (stripX W) :=
      fun _ hx => ((continuousAt_cnorm (ne_stripX hx) (hu.contDiffAt (ne_stripX hx))).pow _).continuousWithinAt
    refine ⟨mul_nonneg hd.le hL.nonneg, _, hsq.integrableOn_compact (kstripX _),
      .of_forall (fun x => by simp), hD hu (by simpa only [Nat.cast_one])⟩
  rw [Measure.volume_eq_prod, strip, ← Measure.prod_restrict, mul_assoc, mul_assoc]
  have hm : ((volume.restrict (stripX W)).prod ν).map Prod.fst ≤
      ENNReal.ofReal (ν.real univ) • volume.restrict (stripX W) := by
    rw [Measure.map_fst_prod, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (hb.lmap_scale measureReal_nonneg measurable_fst.aemeasurable hm).lcongr ?_
  refine .of_forall fun z => ?_
  change cnorm 1 u z.1 = cnorm 1 f (t • z.1)
  simp only [cnorm, rad_smul, dir_smul ht, abs_of_pos ht, u, mul_smul]

def rhs (d d' : Seed) (u : Pt → ℝ) (z : Pt) :=
  |u z| + source (d'.1 - d.1) z

theorem energy [GasAPI] [IngredientAPI] {d d' : Hy Seed} {r : Hy ℝ}
    (h : Gate 1 0 d) (h' : Gate 1 0 d')
    (hm : d'.1 - d.1 ≲g[loc (sob 1)] r) (hp : d'.2 - d.2 ≲g[phaseGauge 1 0] r)
    (W₀ : ℝ) :
    ∃ W ≥ W₀, ∃ K : Set (Mat 4 4), IsCompact K ∧ (∀ M ∈ K, Sliced M) ∧
      ∃ A > 0, ∃ (T : ℝ) (u : Hy (Pt → ℝ)) (F : Hy (Pt → Ten ℝ)),
      Ev (Ingredient d d' T K A u F) ∧
      ∀ a : Hy ℝ, rhs d d' u ∘ scl a ≲g[L2 (volume.restrict (strip W))] r := by
  have hb := h'.modeled.mono (fun _ h => h.base)
  obtain ⟨C, hc, hC⟩ := driver_sound.control hb
  obtain ⟨D, _, hD⟩ := driver_sound.slow h'.modeled
  have hR := driver_sound.ready hb
  let W := max (2 * C) W₀
  obtain ⟨T, ht, hT⟩ := pick_time C D W
  obtain ⟨K, hk, hK, A, ha, he⟩ := IngredientAPI.ingredient h h' T ht
  obtain ⟨u, hu⟩ := ev_exists.mp he
  obtain ⟨F, hf⟩ := ev_exists.mp hu
  refine ⟨W, le_max_right .., K, hk, hK, A, ha, T, u, F, hf, fun a => ?_⟩
  have hcd {d : Hy Seed} (hd : Gate 1 0 d) : Ev (IsCd ↑(1 : ℕ) d.1) := by
    filter_upwards [(src_fst (lower_src hd.src (show 1 ≤ _ from by decide))).mem] with i hi
    rcases hi with ⟨_, hi⟩
    exact hi.1
  obtain ⟨b, hbm, hbr⟩ := hm
  obtain ⟨c, hcp, hcr⟩ := hp
  obtain ⟨B, hB⟩ := source_bound (W + C * T)
  obtain ⟨E, hE⟩ := source_bound W
  refine ⟨cost C D W T A B * (b + c) + E * b, ?_, ?_⟩
  swap
  · rw [Budget.bound_base] at hbr hcr ⊢
    exact ((hbr.add hcr).const_mul _).add (hbr.const_mul _)
  filter_upwards [hbm, hcp, hcd h, hcd h', hR, hC, hD, hf] with i hb hj hd hd' hr hv hw hi
  have hl := absorb ⟨hc, hr, hv, hw⟩ (le_max_left _ W₀) ht hT ha.le
    (hB (hd'.sub hd) ((loc_valid _).mono hb (le_add_of_nonneg_right (phaseGauge_valid.nonneg hj))))
    (phaseGauge_valid.mono hj (le_add_of_nonneg_left ((loc_valid _).nonneg hb))) hi a
  exact hl.lnorm.ladd (hE (hd'.sub hd) hb a)

end Energy

/-!
## Translation gain on a frozen cap (V C1.5)

We estimate the spacetime translation difference of the moment
in L². By duality we can instead integrate the density against
a trigonometric polynomial's translation difference. Pass
the variable streaming derivative from the potential H
to the density; its difference from the frozen derivative only
costs the variation in spacetime velocity on the cap times the
spacetime gradient of H, plus bounded multiples of the phase
gradient. The L² estimates from Freezer cover both costs.
-/

section Pairing
open Filter Set MeasureTheory Gauge Ultra Cyl Micro Avg Bichar

private theorem roll {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V 4 → E} (hg : TPer g)
    (he : EqOn g f cell) (hs : Short f) :
    ∫ x, g x ∂tvol = ∫ x, f x := by
  rw [← hg.integral_closedBall 0, setIntegral_congr_fun measurableSet_closedBall he]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra h
  exact hx (by simpa using (hs h).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2))

open Real
open scoped ComplexConjugate

private theorem dual {f : V 4 → ℂ} (hc : Continuous f) (hs : Short f) {r : ℝ}
    (h : ∀ P : Poly, ‖∫ x, f x * P.wave x‖ ≤ r) : L2 volume f r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h (Classical.ofNonempty))
  let g := wrapFun f
  let a (k : Λ 4) := analyze g (-k)
  have cg := (hs.contDiff_wrap (contDiff_zero.mpr hc)).continuous
  have pg : TPer g := tPer_wrapFun _
  have eg : EqOn g f cell := by
    intro x hx
    apply hs.wrap_eq
    have : ‖x‖ ≤ 1 / 2 := by simpa [cell] using hx
    linarith
  have eq (k) : a k = ∫ x, osc k x * f x := by
    unfold a
    rw [analyze_eq (integrable_tvol cg), neg_neg]
    change (∫ x, osc k x * g x ∂tvol) = _
    exact roll (fun x i => by simp only [tper_osc k x i, pg x i]) (fun x hx => by simp only [eg hx])
      (hs.of_vanish (fun x hx => by simp [hx]))
  have p := (Equiv.neg _).hasSum_iff.mpr (hasSum_analyze_sq (memLp_tvol cg _))
  change HasSum (fun k => ‖a k‖ ^ 2) (∫ x, ‖g x‖ ^ 2 ∂tvol) at p
  refine (Gauge.ball.lof_integrable_sq
    ((hc.norm.pow _).integrable_of_hasCompactSupport
      (hs.of_vanish (by intro x hx; simp [hx])).compact)).lmono
      (Real.sqrt_le_iff.mpr ⟨hr, ?_⟩)
  rw [roll (pg.map (fun z => ‖z‖ ^ 2)) (f := fun x => ‖f x‖ ^ 2)
    (fun x hx => by simp only [eg hx]) (hs.of_vanish (by intro x hx; simp [hx]))] at p
  apply le_of_tendsto' p
  intro s
  set X := ∑ k ∈ s, ‖a k‖ ^ 2
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (sq_nonneg _)
  suffices √X ≤ r by exact (sq_sqrt hX.le).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) this _)
  let b (k) := conj (a k) / √X
  have hb : ∑ k ∈ s, ‖b k‖ ^ 2 ≤ 1 := by
    simp only [b, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, div_pow,
      sq_abs, sq_sqrt hX.le, ← Finset.sum_div]
    exact (div_self hX.ne').le
  have hh := h ⟨s, b, hb⟩
  simp only [Poly.wave, Finset.mul_sum] at hh
  rw [integral_finsetSum] at hh
  · have e k : (∫ x, f x * (osc k x * b k)) = ((‖a k‖ ^ 2 : ℝ) : ℂ) / √X := by
      simp_rw [← mul_assoc, mul_comm (f _) (osc k _)]
      rw [integral_mul_const, ← eq]
      unfold b
      rw [← mul_div_assoc, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [e, ← Finset.sum_div, ← Complex.ofReal_sum] at hh
    change ‖(X : ℂ) / √X‖ ≤ r at hh
    rw [← Complex.ofReal_div, div_sqrt, Complex.norm_real, norm_of_nonneg (sqrt_nonneg X)] at hh
    exact hh
  · intro k _
    exact (hc.mul ((continuous_osc _).mul continuous_const)).integrable_of_hasCompactSupport
      hs.compact.mul_right

def mom (E : Z → ℂ) (x : V 4) := ∫ p, E (x, p)

def stream (v : Z → Z) (E : Z → ℂ) (z : Z) := fderiv ℝ E z (v z)

structure Slice (J : Set (V 3)) (D : Set Z) (v : Z → Z) (E : Z → ℂ) : Prop where
  compact : IsCompact D
  small : ∀ z ∈ D, ‖z.1‖ ≤ 1 / 8
  shell : ∀ z ∈ D, z.2 ∈ J
  cv : ∀ z ∈ D, ContDiffAt ℝ 1 v z
  cd : ContDiff ℝ 1 E
  van : ∀ z ∉ D, E z = 0

namespace Slice

variable {J : Set (V 3)} {D : Set Z} {v : Z → Z} {E : Z → ℂ}
    (h : Slice J D v E)
include h

theorem support : HasCompactSupport E :=
  HasCompactSupport.intro h.compact h.van

theorem cont : Continuous (mom E) := by
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (h.compact.image continuous_snd) h.cd.continuous.continuousOn ?_)
  exact fun x p _ hp => h.van (x, p) (fun hz => hp ⟨(x, p), hz, rfl⟩)

theorem zero {x : V 4} (hx : 1 / 8 < ‖x‖) : mom E x = 0 := by
  have hp (p) : E (x, p) = 0 := h.van _ (fun hz => hx.not_ge (h.small _ hz))
  simp [mom, hp]

theorem short : Short (mom E) := by
  intro x hx
  contrapose! hx
  exact h.zero ((by norm_num : (1 : ℝ) / 8 ≤ 1 / 4).trans_lt hx)

theorem jump_pair (t : V 4) (P : Poly) :
    ∫ x, jump (-t) (mom E) x * P.wave x =
      ∫ z in D, E z * jump t P.wave z.1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by intro z hz; rw [h.van z hz, zero_mul]),
    Measure.volume_eq_prod, integral_prod]
  · simp only [integral_mul_const]
    change _ = ∫ x, mom E x * jump t P.wave x
    simp only [jump, sub_mul, mul_sub]
    have i (w : V 4 → ℂ) (c : Continuous w) :
        Integrable (fun x => mom E x * w x) volume :=
      (h.cont.mul c).integrable_of_hasCompactSupport h.short.compact.mul_right
    have i₁ := i (fun x => P.wave (x + t)) (P.wave_cont.comp' (continuous_id'.add continuous_const))
    have i₀ := i _ P.wave_cont
    rw [integral_sub _ i₀, integral_sub i₁ i₀]
    · rw [← integral_add_right_eq_self _ t]
      simp
    · simpa using i₁.comp_add_right (-t)
  · exact (h.cd.continuous.mul
      ((P.wave_cont.comp' (continuous_fst.add continuous_const)).sub
        (P.wave_cont.comp' continuous_fst))).integrable_of_hasCompactSupport h.support.mul_right

theorem estimate {t : V 4} (ht : ‖t‖ ≤ 1 / 8) {r : ℝ}
    (hp : ∀ P : Poly, ‖∫ z in D, E z * jump t P.wave z.1‖ ≤ r) :
    L2 volume (jump (-t) (mom E)) r := by
  refine dual (f := jump (-t) (mom E)) ((h.cont.comp' (continuous_id'.add continuous_const)).sub h.cont)
    ?_ (by intro P; rw [h.jump_pair]; exact hp P)
  intro x hx
  contrapose! hx
  have := norm_add_le (x + -t) t
  rw [neg_add_cancel_right] at this
  rw [jump, h.zero (by linarith), h.zero (by linarith), sub_zero]

end Slice

/-! ### Streaming test -/

private theorem flux_zero {D : Set Z} (k : IsCompact D)
    {φ : Z → ℂ} (c : ∀ z ∈ D, ContDiffAt ℝ 1 φ z)
    (hz : ∀ z ∉ D, φ z = 0) (u : Z) :
    IntegrableOn (fun z => fderiv ℝ φ z u) D ∧ (∫ z in D, fderiv ℝ φ z u) = 0 := by
  classical
  have ev z (h : z ∉ D) : φ =ᶠ[nhds z] fun _ => 0 := by
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds h] with y hy using hz _ hy
  have cd : ContDiff ℝ 1 φ := contDiff_iff_contDiffAt.mpr fun z =>
    if h : z ∈ D then c z h else contDiffAt_const.congr_of_eventuallyEq (ev z h)
  have zero z (h : z ∉ D) : fderiv ℝ φ z u = 0 := by rw [(ev z h).fderiv_eq]; simp
  have i : Integrable (fun z => fderiv ℝ φ z u) volume :=
    ((cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.intro k zero)
  refine ⟨i.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => 1) (g := φ) (μ := volume) (v := u)
    (by simp) (by simpa) (by simpa using cd.continuous.integrable_of_hasCompactSupport (.intro k hz))
    (by fun_prop) (fun z _ => cd.differentiable one_ne_zero z)

private abbrev basis := Module.finBasis ℝ Z
private def coord (i) := (basis.coord i).toContinuousLinearMap
private def tr : (Z →L[ℝ] Z) →L[ℝ] ℝ :=
  ∑ i, coord i ∘L ContinuousLinearMap.apply ℝ Z (basis i)

private def adv (v : Z → Z) (E : Z → ℂ) (z : Z) :=
  stream v E z + tr (fderiv ℝ v z) • E z

private theorem ibp {J : Set (V 3)} {D : Set Z} {v : Z → Z} {E : Z → ℂ}
    (h : Slice J D v E) {H : Z → ℂ} (c : ∀ z ∈ D, ContDiffAt ℝ 1 H z)
    {w : Z → ℂ} (hw : Continuous w) :
    ∫ z in D, E z * w z =
      ∫ z in D, E z * (w z - stream v H z) - adv v E z * H z := by
  let f z := E z * H z
  let φ i z := coord i (v z) • f z
  have hz i := flux_zero h.compact (φ := φ i) (fun z dz =>
    ((coord i).contDiff.contDiffAt.comp z (h.cv z dz)).smul (h.cd.contDiffAt.mul (c z dz)))
    (by intro z dz; simp [φ, f, h.van z dz]) (basis i)
  symm
  calc
    _ = ∫ z in D, E z * w z - ∑ i, fderiv ℝ (φ i) z (basis i) := ?_
    _ = _ := by
      rw [integral_sub (f := fun z => E z * w z)
        ((h.cd.continuous.mul hw).continuousOn.integrableOn_compact h.compact)
        (integrable_finsetSum _ fun i _ => (hz i).1), integral_finsetSum _ (fun i _ => (hz i).1)]
      simp only [(hz _).2, Finset.sum_const_zero, sub_zero]
  apply setIntegral_congr_fun h.compact.measurableSet
  intro z dz
  have dv := (h.cv z dz).differentiableAt one_ne_zero
  have df : DifferentiableAt ℝ f z :=
    (h.cd.differentiable one_ne_zero z).mul ((c z dz).differentiableAt one_ne_zero)
  have e i : fderiv ℝ (φ i) z (basis i) =
      fderiv ℝ f z (coord i (v z) • basis i) + coord i (fderiv ℝ v z (basis i)) • f z := by
    change fderiv ℝ (((coord i) ∘ v) • f) z _ = _
    rw [(((coord i).hasFDerivAt.comp z dv.hasFDerivAt).smul df.hasFDerivAt).fderiv]
    simp
  have b : ∑ i, coord i (v z) • basis i = v z := basis.sum_repr _
  simp_rw [e, Finset.sum_add_distrib]
  rw [← map_sum, b, ← Finset.sum_smul]
  have g := ((h.cd.differentiable one_ne_zero z).hasFDerivAt.mul
    ((c z dz).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  change fderiv ℝ f z = _ at g
  rw [g]
  simp [adv, stream, tr, f, Complex.real_smul]
  ring

theorem through_clm {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (l : X →L[ℝ] Y) {x : Hy X} {r : Hy ℝ} (h : ‖x‖ ≲ r) : ‖l x‖ ≲ r :=
  (Bound.of_le (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => l.le_opNorm _)).trans (h.const_mul _)

private theorem moving {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {r s : Hy ℝ} {D : Hy (Set Z)}
    (h : Ev (MeasurableSet D)) {v : Hy (Z → X)}
    (hv : ∀ z : Hy Z, Ev (z ∈ D) → ‖v z‖ ≲ s) (F : Hy (Z → X →L[ℝ] ℂ))
    (hf : ∀ u : X, (fun z => F z u) ≲g[L2 (volume.restrict D)] r) :
    (fun z => F z (v z)) ≲g[L2 (volume.restrict D)] s * r := by
  let b := Module.finBasis ℝ X
  refine (GBound.lsum (u := fun i z => b.repr (v z) i • F z (b i)) (T := Finset.univ)
    (fun i _ => (hf (b i)).lscaleOn (· ∈ D) (h.mono fun h => ae_restrict_mem h) ?_)).congr ?_
  · intro z hz
    simp only [norm_smul]
    exact Budget.of_bound _ ((through_clm (b.coord i).toContinuousLinearMap (hv z hz)).mul .rfl)
  · filter_upwards with j
    funext z
    simp only [← map_smul, ← map_sum, b.sum_repr]

/-- A localization where freezing costs a spacetime velocity
error O(`d.r^10`) at the price of a cutoff derivative loss
O(`d.r^(-10)`). Translation size ≤ `d.r^20`. -/
structure Cap (K : Set (Mat 4 4)) (J : Set (V 3)) (d : Hy Freeze)
    (D : Hy (Set Z)) (v : Hy (Z → Z)) (E : Hy (Z → ℂ)) (r : Hy ℝ) : Prop where
  frost : Frost K J d
  size : Ev (d.r ≤ 1)
  slice : Ev (Slice J D v E)
  bounded : ∀ z : Hy Z, Ev (z ∈ D) → ‖fderiv ℝ v z‖ ≲ 1
  close : ∀ z : Hy Z, Ev (z ∈ D) → ‖(v z).1 - tang d.g z.2‖ ≲ d.r ^ 10
  turn : ∀ z : Hy Z, Ev (z ∈ D) → ‖(v z).2‖ ≲ 1
  mass : E ≲g[L2 (volume.restrict D)] r
  flow : stream v E ≲g[L2 (volume.restrict D)] (d.r ^ 10)⁻¹ * r

theorem grow {p r : Hy ℝ} (hp : Ev (0 < p)) (hs : Ev (p ≤ 1)) :
    r ≲ (p ^ 10)⁻¹ * r := by
  have a : 1 ≲ (p ^ 10)⁻¹ := by
    refine Bound.of_le (Eventually.of_forall fun _ => zero_le_one) ?_
    filter_upwards [hp, hs] with i h s
    exact (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ h.le s)
  simpa only [one_mul] using a.mul (Bound.refl r)

namespace Cap

variable {K : Set (Mat 4 4)} {J : Set (V 3)} {d : Hy Freeze}
    {D : Hy (Set Z)} {v : Hy (Z → Z)} {E : Hy (Z → ℂ)} {r : Hy ℝ}
    (h : Cap K J d D v E r)
include h

theorem meas : Ev (MeasurableSet D) := h.slice.mono fun h => h.compact.measurableSet

theorem sub : Ev (D ⊆ cell ×ˢ J) := h.slice.mono fun h _ hz =>
  ⟨by simpa [cell] using (h.small _ hz).trans (by norm_num : (1 : ℝ) / 8 ≤ 1 / 2), h.shell _ hz⟩

theorem pos : Ev (0 < d.r) := h.frost.good.mono fun h => h.2.1

theorem error (P : Hy Poly) :
    (fun z => jump d.h P.wave z.1 - stream v (P.H d) z) ≲g[L2 (volume.restrict D)] d.r := by
  have dx := moving h.meas (v := fun z => (v z).1 - tang d.g z.2) h.close
    (fun z => fderiv ℝ (P.H d) z ∘L ContinuousLinearMap.inl ℝ _ _)
    (fun u => (h.frost.dx P u).lsubset h.sub)
  have dp := moving h.meas (v := fun z => (v z).2) h.turn
    (fun z => fderiv ℝ (P.H d) z ∘L ContinuousLinearMap.inr ℝ _ _)
    (fun u => (h.frost.dp P u).lsubset h.sub)
  have a : d.r ^ 10 * (d.r ^ 5)⁻¹ ≲ d.r := by
    apply Bound.of_abs_le
    filter_upwards [h.pos, h.size] with i p s
    rw [show d.r ^ 10 * (d.r ^ 5)⁻¹ = d.r ^ 5 by field_simp,
      abs_of_pos (by positivity), abs_of_pos p]
    exact pow_le_of_le_one p.le s (by decide)
  have b : 1 * d.r ^ 10 ≲ d.r := by
    apply Bound.of_abs_le
    filter_upwards [h.pos, h.size] with i p s
    rw [one_mul, abs_of_pos (by positivity), abs_of_pos p]
    exact pow_le_of_le_one p.le s (by decide)
  refine (((h.frost.residue P).lsubset h.sub).lsub ((dx.trans (Budget.of_bound _ a)).ladd
    (dp.trans (Budget.of_bound _ b)))).congr ?_
  filter_upwards with i
  funext z
  simp only [Poly.residue, jump, stream, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [sub_sub, ← map_add, ← map_add]
  congr 2
  ext <;> simp

private theorem advection :
    adv v E ≲g[L2 (volume.restrict D)] (d.r ^ 10)⁻¹ * r := by
  unfold adv
  refine h.flow.ladd (GBound.trans (h.mass.ldomOn (· ∈ D)
    (h.meas.mono fun h => ae_restrict_mem h) ?_) (Budget.of_bound _ (grow h.pos h.size)))
  intro z hz
  apply Budget.of_bound
  simpa only [norm_smul, one_mul] using
    (through_clm tr (h.bounded z hz)).mul (Bound.refl ‖E z‖)

def test (d : Freeze) (D : Set Z) (E : Z → ℂ) (P : Poly) :=
  ‖∫ z in D, E z * jump d.h P.wave z.1‖

theorem pairing (P : Hy Poly) : test d D E P ≲ d.r * r := by
  have b : (d.r ^ 10)⁻¹ * r * d.r ^ 15 ≲ d.r * r := by
    apply Bound.of_abs_le
    filter_upwards [h.pos, h.size] with i hp hs
    rw [show (d.r ^ 10)⁻¹ * r * d.r ^ 15 = d.r ^ 5 * r by field_simp, abs_mul, abs_mul d.r,
      abs_of_pos (by positivity), abs_of_pos hp]
    gcongr
    exact pow_le_of_le_one hp.le hs (by decide)
  have bound :
      (fun z => E z * (jump d.h P.wave z.1 - stream v (P.H d) z)
        - adv v E z * P.H d z) ≲g[L1 (volume.restrict D)] d.r * r := by
    apply GBound.lsub
    · simpa only [mul_comm] using
        h.mass.lcs (h.error P)
          (h := fun z => E z * (jump d.h P.wave z.1 - stream v (P.H d) z))
          (by intro; simp only [norm_mul]; exact Budget.Bound.refl _)
    · exact (h.advection.lcs ((h.frost.bound P).lsubset h.sub)
        (by intro; simp only [norm_mul]; exact Budget.Bound.refl _)).trans (Budget.of_bound _ b)
  have g := bound.lintegral
  rw [Budget.bound_base] at g
  refine (Bound.of_ev_eq ?_).trans g
  filter_upwards [h.slice, h.frost.cd P] with i hs cd
  unfold test
  exact congrArg _ (ibp hs (fun z hz => cd z (hs.shell _ hz))
    ((P.wave_cont.comp' (continuous_fst.add continuous_const)).sub (P.wave_cont.comp' continuous_fst)))

theorem jump_bound (ht : Ev (‖d.h‖ ≤ 1 / 8)) :
    jump (-d.h) (mom E) ≲g[L2 volume] d.r * r := by
  obtain ⟨C, hC, _, ev⟩ := Budget.base.uniform (fun _ => True)
    (test d D E) (fun _ => d.r * r) (fun P _ => Budget.of_bound _ (h.pairing P))
  refine ⟨C * |d.r * r|, ?_, ?_⟩
  · filter_upwards [ev, h.slice, ht] with i he hs ht
    exact hs.estimate ht (fun P => (le_abs_self _).trans (he P trivial))
  · apply Budget.of_bound
    simpa only [one_mul] using Bound.mul hC (abs_same (d.r * r)).bound

end Cap

end Pairing

/-!
## Velocity averaging on the whole slice (V C1.5)

Apply the frozen-cap result after a cutoff. On each ball we
control the translation difference in terms of energy on an
enlarged ball. Integrate in centers.
-/

section Average
open Filter Set MeasureTheory Gauge Ultra Cyl Micro Avg Bichar Real Metric

def root (R : ℝ) := √(volume.real (closedBall (0 : V 4) R))

section Centers
variable {X : Type} [MeasurableSpace X] {Y : Type} [NormedAddCommGroup Y]

/-- Local L² cost in balls in the x variable. -/
def scan (pr : X → V 4) (μ : Measure X) (f : X → Y) (R : ℝ) (y : V 4) :=
  √(∫ x in pr ⁻¹' closedBall y R, ‖f x‖ ^ 2 ∂μ)

theorem scan_mass {pr : X → V 4} (hpr : Measurable pr) {μ : Measure X} [SFinite μ]
    {f : X → Y} (h : Integrable (fun x => ‖f x‖ ^ 2) μ) (R : ℝ) :
    Integrable (fun y => ‖scan pr μ f R y‖ ^ 2) volume ∧
    (∫ y, ‖scan pr μ f R y‖ ^ 2) = root R ^2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let S := {p : V 4 × X | dist (pr p.2) p.1 ≤ R}
  let g := S.indicator (fun p => ‖f p.2‖ ^ 2)
  have row (y) : ‖scan pr μ f R y‖ ^ 2 = ∫ x, g (y, x) ∂μ := by
    rw [scan, norm_eq_abs, sq_abs, sq_sqrt (by positivity),
      ← integral_indicator (hpr measurableSet_closedBall)]
    rfl
  have col (x) : (fun y => g (y, x)) = (closedBall (pr x) R).indicator (fun _ => ‖f x‖ ^ 2) := by
    ext y
    simp only [g, S, indicator, mem_ofPred, mem_closedBall, dist_comm]
  have m : AEStronglyMeasurable g (volume.prod μ) :=
    h.aestronglyMeasurable.comp_snd.indicator
      (measurableSet_le ((hpr.comp measurable_snd).dist measurable_fst) measurable_const)
  have e (x) : (∫ y, g (y, x)) = root R ^ 2 * ‖f x‖ ^ 2 := by
    rw [col, integral_indicator measurableSet_closedBall, setIntegral_const,
      root, sq_sqrt measureReal_nonneg, Measure.real, volume.addHaar_closedBall_center]
    rfl
  have i : Integrable g (volume.prod μ) := by
    refine (integrable_prod_iff' m).mpr ⟨Eventually.of_forall (fun x => ?_), ?_⟩
    · rw [col, integrable_indicator_iff measurableSet_closedBall]
      exact continuousOn_const.integrableOn_compact (isCompact_closedBall ..)
    · have n (z) : ‖g z‖ = g z := norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)
      simp only [n, e]
      exact h.const_mul _
  simp only [row]
  refine ⟨i.integral_prod_left, ?_⟩
  rw [← integral_prod g i, integral_prod_symm _ i]
  simp only [e, integral_const_mul]

theorem by_scan {pr : X → V 4} (hpr : Measurable pr)
    {μ : Hy (Measure X)} [∀ [UIdx], SFinite μ] {f : Hy (X → Y)} {r R : Hy ℝ}
    (h : Ev (Integrable (fun x => ‖f x‖ ^ 2) μ)) (hr : Ev (0 < R)) :
    (scan pr μ f R ≲g[L2 volume] root R * r) ↔ (f ≲g[L2 μ] r) := by
  have pos : Ev (0 < root R ^ 2) := hr.mono fun h =>
    pow_pos (sqrt_pos.mpr (ENNReal.toReal_pos
      (measure_closedBall_pos _ _ h).ne' (isCompact_closedBall ..).measure_lt_top.ne)) _
  constructor
  · intro b
    apply GBound.lof_integral_sq h
    have c := b.lintegral_sq
    rw [Budget.bound_base] at c ⊢
    refine ((Bound.refl (root R ^2)⁻¹).mul c).congr ?_ ?_
    · filter_upwards [h, pos] with i h p
      rw [(scan_mass hpr h R).2, inv_mul_cancel_left₀ p.ne']
    · exact pos.mono fun p => by rw [mul_pow, inv_mul_cancel_left₀ p.ne']
  · intro b
    refine GBound.lof_integral_sq (h.mono fun h => (scan_mass hpr h R).1) ?_
    have c := b.lintegral_sq
    rw [Budget.bound_base] at c ⊢
    exact ((Bound.refl (root R ^2)).mul c).congr (h.mono fun h => (scan_mass hpr h R).2.symm)
      (Eventually.of_forall fun _ => (mul_pow _ _ _).symm)

theorem root_compare {p : ℝ} (hp : 0 < p) {R : Hy ℝ} (hr : Ev (0 < R)) :
    root (p * R) ≲ root R := by
  refine (Bound.of_ev_eq ?_).trans ((Bound.refl (root R)).const_mul
    (√(p ^ Module.finrank ℝ (V 4))))
  filter_upwards [hr] with i h
  unfold root Measure.real
  rw [volume.addHaar_closedBall_mul _ hp.le h.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), sqrt_mul (by positivity)]

theorem scan_one {μ : Hy (Measure X)} {pr : X → V 4}
    {f : Hy (X → Y)} {r R : Hy ℝ} {y : Hy (V 4)}
    (h : Ev (Integrable (fun x => ‖f x‖ ^ 2) μ)) :
    (‖scan pr μ f R y‖ ≲ r) ↔
    (f ≲g[L2 (μ.restrict (pr ⁻¹' closedBall y R))] r) := by
  simp only [scan, norm_of_nonneg (sqrt_nonneg _)]
  constructor
  · intro b
    exact ⟨_, h.mono fun h => Gauge.ball.lof_integrable_sq h.integrableOn, Budget.of_bound _ b⟩
  · rintro ⟨a, g, b⟩
    rw [Budget.bound_base] at b
    exact (Bound.of_le (Eventually.of_forall fun _ => sqrt_nonneg _)
      (g.mono fun g => sqrt_le_iff.mpr ⟨g.lnonneg, g.lintegral_sq⟩)).trans b

end Centers

def both (v : Z → Z) (E : Z → ℂ) (z : Z) := (E z, stream v E z)

def disk (y : V 4) (R : ℝ) (D : Set Z) := Prod.fst ⁻¹' closedBall y (3 * R) ∩ D

/-- Macroscopic slice with bounded velocity fields that
freeze on small balls. `y` can be anywhere (cost compared
only on `D`). -/
structure Frame (K : Set (Mat 4 4)) (C δ : ℝ)
    (J : Set (V 3)) (D : Set Z) (v : Z → Z) (E : Z → ℂ) : Prop
    extends Slice J D v E where
  pos : 0 < C
  vel : ∀ z ∈ D, ‖v z‖ ≤ C
  dv : ∀ z ∈ D, ‖fderiv ℝ v z‖ ≤ C
  freeze : ∀ (y : V 4) (R : ℝ), 0 < R → R ≤ δ →
    ∃ g ∈ K, ∀ z ∈ disk y R D, ‖(v z).1 - tang g z.2‖ ≤ C * R

def bump : ContDiffBump (0 : V 4) := ⟨2, 3, by norm_num, by norm_num⟩

def trim (y : V 4) (R : ℝ) (E : Z → ℂ) (z : Z) :=
  bump (R⁻¹ • (z.1 - y)) • E z

theorem trim_le (v : Z → Z) (y : V 4) (R : ℝ) (E : Z → ℂ) (z : Z) :
    ‖trim y R E z‖ ≤ ‖both v E z‖ := by
  rw [trim, norm_smul, norm_of_nonneg (bump.nonneg)]
  exact (mul_le_of_le_one_left (norm_nonneg _) bump.le_one).trans (norm_fst_le (both v E z))

theorem trim_jump {t y x : V 4} {R : ℝ} (E : Z → ℂ)
    (hr : 0 < R) (ht : ‖t‖ ≤ R) (hx : x ∈ closedBall y R) :
    jump t (mom (trim y R E)) x = jump t (mom E) x := by
  have a (w) (hw : dist w y ≤ 2 * R) : mom (trim y R E) w = mom E w := by
    have hb : bump (R⁻¹ • (w - y)) = 1 := by
      apply bump.one_of_mem_closedBall
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hr, ← dist_eq_norm_sub, mul_comm]
      exact hw
    simp only [mom, trim, hb, one_smul]
  rw [mem_closedBall] at hx
  rw [jump, jump, a, a x (by linarith)]
  exact (dist_triangle _ x _).trans (by rw [dist_eq_norm_sub, add_sub_cancel_left]; linarith)

theorem Slice.trimmed {J : Set (V 3)} {D : Set Z} {v : Z → Z} {E : Z → ℂ}
    (h : Slice J D v E) (y : V 4) {R : ℝ} (hr : 0 < R) :
    Slice J (disk y R D) v (trim y R E) where
  compact := h.compact.inter_left (isClosed_closedBall.preimage continuous_fst)
  small z hz := h.small z hz.2
  shell z hz := h.shell z hz.2
  cv z hz := h.cv z hz.2
  cd := ((bump.contDiff (n := 1)).comp (f := fun z : Z => R⁻¹ • (z.1 - y))
    (by fun_prop)).smul h.cd
  van := by
    intro z hz
    by_cases hz' : z ∈ D
    · rw [trim, bump.zero_of_le_dist, zero_smul]
      rw [dist_zero_right, norm_smul, norm_of_nonneg (by positivity),
        le_inv_mul_iff₀ hr, ← dist_eq_norm_sub, mul_comm]
      exact le_of_not_ge fun he => hz ⟨he, hz'⟩
    · rw [trim, h.van _ hz', smul_zero]

private theorem trim_stream (C : ℝ) :
    ∃ A : ℝ, ∀ (v : Z → Z) (E : Z → ℂ) (y : V 4) (R : ℝ) (z : Z),
      ContDiff ℝ 1 E → 0 < R → R ≤ 1 → ‖v z‖ ≤ C →
      ‖stream v (trim y R E) z‖ ≤ A * (R⁻¹ * ‖both v E z‖) := by
  have cd : ContDiff ℝ 1 (bump : V 4 → ℝ) := bump.contDiff (n := 1)
  obtain ⟨B, b⟩ := (cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (bump.hasCompactSupport.fderiv _)
  have b0 := (norm_nonneg _).trans (b 0)
  refine ⟨1 + B * C, ?_⟩
  intro v E y R z h hr hs hv
  let w := R⁻¹ • (z.1 - y)
  have eq : stream v (trim y R E) z =
      bump w • stream v E z + fderiv ℝ (bump : V 4 → ℝ) w (R⁻¹ • (v z).1) • E z := by
    have e := (((cd.differentiable one_ne_zero w).hasFDerivAt.comp z
      (((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.sub_const y).const_smul R⁻¹)).smul
      ((h.differentiable one_ne_zero z).hasFDerivAt)).fderiv
    change fderiv ℝ (trim y R E) z = _ at e
    rw [stream, e]
    rfl
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, norm_of_nonneg bump.nonneg]
  have hc := (norm_nonneg _).trans hv
  calc
    _ ≤ R⁻¹ * ‖both v E z‖ + (B * (R⁻¹ * C)) * ‖both v E z‖ := by
      gcongr
      · exact bump.le_one.trans ((one_le_inv₀ hr).mpr hs)
      · exact norm_snd_le (both v E z)
      · refine (ContinuousLinearMap.le_opNorm ..).trans ?_
        rw [norm_smul, norm_of_nonneg (by positivity)]
        gcongr
        · exact b _
        · exact (norm_fst_le _).trans hv
      · exact norm_fst_le (both v E z)
    _ = _ := by ring

namespace Slice
variable {J : Set (V 3)} {D : Set Z} {v : Z → Z} {E : Z → ℂ}
    (h : Slice J D v E)
include h

theorem moment (k : IsCompact J) {r : ℝ} (g : L2 (volume.restrict D) (both v E) r) :
    L2 volume (mom E) (√((volume.restrict J).real univ) * r) := by
  have : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr k.measure_lt_top.ne
  have e : L2 volume E r := by
    refine (g.lindicator h.compact.measurableSet).ldom ?_
    intro z
    by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      exact norm_fst_le (both v E z)
    · rw [h.van z hz, norm_zero]
      exact norm_nonneg _
  have p : L2 (volume.prod (volume.restrict J)) E r := by
    have m := e.lrestrict (u := univ ×ˢ J)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at m
    exact m
  refine (marginal p).lcongr (Eventually.of_forall fun x => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
    h.van _ (fun hz => hp (h.shell (x, p) hz))

theorem int_both : Integrable (fun z => ‖both v E z‖ ^ 2) (volume.restrict D) := by
  have c : ContinuousOn v D := fun z hz => (h.cv z hz).continuousAt.continuousWithinAt
  exact ((h.cd.continuous.continuousOn.prodMk
    ((h.cd.continuous_fderiv one_ne_zero).continuousOn.clm_apply c)).norm.pow _).integrableOn_compact
    h.compact

theorem int_jump (t : V 4) :
    Integrable (fun x => ‖jump t (mom E) x‖ ^ 2) volume := by
  have c : Continuous (jump t (mom E)) := (h.cont.comp' (continuous_id'.add continuous_const)).sub h.cont
  apply (c.norm.pow _).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (isCompact_closedBall 0 (‖t‖+1 / 8)) ?_
  intro x hx
  have a : ‖t‖+1 / 8 < ‖x‖ := by simpa using hx
  have b := norm_sub_le (x + t) t
  rw [add_sub_cancel_right] at b
  change ‖jump t (mom E) x‖ ^2 = 0
  rw [jump, h.zero (by linarith), h.zero (by linarith [norm_nonneg t])]
  simp

end Slice

/-- Global slice with energy bound. -/
structure Charted (K : Set (Mat 4 4)) (J : Set (V 3)) (C δ : ℝ)
    (D : Hy (Set Z)) (v : Hy (Z → Z)) (E : Hy (Z → ℂ)) (r : Hy ℝ) : Prop where
  kK : IsCompact K
  sliced : ∀ g ∈ K, Sliced g
  kJ : IsCompact J
  away : ∀ p ∈ J, p ≠ 0
  pos : 0 < δ
  frame : Ev (Frame K C δ J D v E)
  bound : both v E ≲g[L2 (volume.restrict D)] r

namespace Charted

variable {K : Set (Mat 4 4)} {J : Set (V 3)} {C δ : ℝ}
    {D : Hy (Set Z)} {v : Hy (Z → Z)} {E : Hy (Z → ℂ)} {r : Hy ℝ}
    (h : Charted K J C δ D v E r)
include h

theorem mass : mom E ≲g[L2 volume] r := by
  obtain ⟨a, g, b⟩ := h.bound
  exact ⟨_, (h.frame.and g).mono fun p => p.1.toSlice.moment h.kJ p.2,
    by rw [Budget.bound_base] at b ⊢; exact b.const_mul _⟩

section Small

variable {p : Hy ℝ} {t : Hy (V 4)}
    (hp : Ev (0 < p)) (hs : Ev (p ≤ 1))
    (hd : Ev (p ^ 10 ≤ δ)) (ht : Ev (‖t‖ ≤ p ^ 20)) (hu : Ev (‖t‖ ≤ 1 / 8))
include hp hs hd ht hu

/- Apply the frozen-cap estimate, with local energy cost. -/

theorem on_ball {b : Hy ℝ} (y : Hy (V 4))
    (g : both v E ≲g[L2 (volume.restrict (disk y (p ^ 10) D))] b) :
    jump t (mom E) ≲g[L2 (volume.restrict (closedBall y (p ^ 10)))] p * b := by
  have po : Ev (0 < p ^ 10) := hp.mono fun h => pow_pos h _
  obtain ⟨g₀, fr⟩ := ev_exists.mp
    (((h.frame.and po).and hd).mono fun h => h.1.1.freeze y _ h.1.2 h.2)
  have sl := (h.frame.and po).mono fun h => h.1.toSlice.trimmed y h.2
  have cap : Cap K J ⟨g₀, -t, p⟩ (disk y (p ^ 10) D) v (trim y (p ^ 10) E) b := by
    refine ⟨⟨h.kK, h.sliced, h.kJ, h.away, ?_⟩, hs, sl, ?_, ?_, ?_, g.lle
      (Eventually.of_forall fun _ z => trim_le ..), ?_⟩
    · filter_upwards [fr, hp, ht] with i f p t
      exact ⟨f.1, p, by simpa using t⟩
    · intro z hz
      refine (Bound.of_le (Eventually.of_forall fun _ => norm_nonneg _)
        ((h.frame.and hz).mono fun p => p.1.dv _ p.2.2)).trans (.const _)
    · intro z hz
      exact (Bound.of_le (Eventually.of_forall fun _ => norm_nonneg _)
        ((fr.and hz).mono fun p => p.1.2 _ p.2)).trans ((Bound.refl _).const_mul _)
    · intro z hz
      exact (Bound.of_le (Eventually.of_forall fun _ => norm_nonneg _)
        ((h.frame.and hz).mono fun p => (norm_snd_le _).trans (p.1.vel _ p.2.2))).trans (.const _)
    · obtain ⟨A, a⟩ := trim_stream C
      refine g.lscaleOn (· ∈ disk y (p ^ 10) D) (sl.mono fun h => ae_restrict_mem h.compact.measurableSet) ?_
      intro z hz
      apply Budget.of_bound
      refine (Bound.of_le (Eventually.of_forall fun _ => norm_nonneg _) ?_).trans ((Bound.refl _).const_mul A)
      filter_upwards [h.frame, hp, hs, hz] with i h p s hz
      exact a _ _ _ _ _ h.cd (pow_pos p _) (pow_le_one₀ p.le s) (h.vel _ hz.2)
  have m := cap.jump_bound (by simpa using hu)
  simp only [neg_neg] at m
  refine m.lrestrict.lcongr ?_
  filter_upwards [hp, hs, ht] with i h s t
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  exact trim_jump _ (pow_pos h _) (t.trans (pow_le_pow_of_le_one h.le s (by decide))) hx

/- Transfer to global costs; the volumes of balls
at bounded radius ratios are comparable. -/

theorem small : jump t (mom E) ≲g[L2 volume] p * r := by
  have i := h.frame.mono fun h => h.toSlice.int_both
  have j := h.frame.mono fun h => h.toSlice.int_jump t
  have hr : Ev (0 < p ^ 10) := hp.mono fun h => pow_pos h _
  have big := ((by_scan measurable_fst i
    (hr.mono fun h => mul_pos (by norm_num : (0 : ℝ) < 3) h)).mpr h.bound).trans
    (Budget.of_bound _ ((root_compare (by norm_num) hr).mul .rfl))
  apply (by_scan measurable_id j hr).mp
  refine (big.lscale (s := p) ?_).trans (Budget.of_bound _
    (Bound.of_ev_eq (Eventually.of_forall fun _ => mul_left_comm ..)))
  intro y
  apply Budget.of_bound
  refine (scan_one j).mpr (h.on_ball hp hs hd ht hu y ?_)
  have g := (scan_one (pr := Prod.fst) (y := y) (R := 3 * p ^ 10) i).mp .rfl
  simp only [Measure.restrict_restrict (measurable_fst measurableSet_closedBall)] at g
  exact g

end Small

theorem translation {p : Hy ℝ} {t : Hy (V 4)}
    (hp : Ev (0 < p)) (hs : Ev (p ≤ 1)) (ht : Ev (‖t‖ ≤ p ^ 20)) :
    jump t (mom E) ≲g[L2 volume] p * r := by
  by_cases b : 1 ≲ p
  · have m := h.mass
    refine ((m.lmp (t := fun x => x + t) (Eventually.of_forall fun _ =>
      measurePreserving_add_right _ _)).lsub m).trans (Budget.of_bound _ ?_)
    simpa only [one_mul] using b.mul (Bound.refl r)
  · change p ≺ 1 at b
    have tiny {a} (ha : 0 < a) (n : ℕ) (hn : n ≠ 0) : Ev (p ^ n ≤ a) := by
      filter_upwards [hp, hs, b.lt_mul ha] with i p s t
      simpa using (pow_le_of_le_one p.le s hn).trans ((le_abs_self _).trans t.le)
    exact h.small hp hs (tiny h.pos _ (by decide)) ht
      ((ht.and (tiny (by norm_num) _ (by decide))).mono fun h => h.1.trans h.2)

end Charted

end Average

/-! ## Application to spots -/

open Filter Set MeasureTheory Gauge Ultra Cyl Micro Avg Damping Damping.Driver EAlg Real Metric

def corr (q : Z × Z) : Z := (q.2.1, (rad q.1.1)⁻¹ • q.2.2)

def vel (g : Tensor) (a : ℝ) (z : Z) := corr (z, vPair g (scl a z))

def cutoff (z : Z) := spotIn z.1

theorem cd_cutoff : ContDiff ℝ 1 cutoff :=
  (mask_spotIn.smooth.of_le (by simp)).comp contDiff_fst

variable {z : Z} {W : ℝ}

theorem cd_corr {q : Z × Z} (h : q.1 ∈ strip W) : ContDiffAt ℝ 1 corr q := by
  have cd : ContDiffAt ℝ 1 (fun q : Z × Z => rad q.1.1) q :=
    (contDiffAt_rad (ne_stripX h.1)).comp q (f := fun q : Z × Z => q.1.1) contDiffAt_id.fst.fst
  exact contDiffAt_id.snd.fst.prodMk ((cd.inv
    (exp_pos _ |>.trans_le h.1.1).ne').smul contDiffAt_id.snd.snd)

theorem push_vel (g : Tensor) (a : ℝ) (hz : z ∈ strip W) :
    scl a (vel g a z) = (rad z.1)⁻¹ • raw g (scl a z) := by
  have e : rad (scl a z).1 = exp a * rad z.1 := by
    change rad (exp a • z.1) = _
    simpa [abs_of_pos (exp_pos _)] using rad_smul (exp a) z.1
  refine Prod.ext ?_ rfl
  change exp a • (vel g a z).1 = (rad z.1)⁻¹ • (rad (scl a z).1 • (vel g a z).1)
  rw [e, mul_comm (exp a), mul_smul, inv_smul_smul₀ (exp_pos _ |>.trans_le hz.1.1).ne']

def square := (spotBand : Set (V 4)) ×ˢ shellP

structure Tube (δ W : ℝ) : Prop where
  pos : 0 < δ
  cover : ∀ x ∈ spotBand, closedBall x (3 * δ) ⊆ stripX W

theorem Tube.sub {δ} (t : Tube δ W) : square ⊆ strip W :=
  fun _ h => ⟨t.cover _ h.1 (mem_closedBall_self (by have := t.pos; positivity)), h.2⟩

theorem tube : ∃ δ W₀, ∀ W ≥ W₀, Tube δ W := by
  obtain ⟨ε, p, hs⟩ := (isCompact_spotBand (n := 4)).exists_cthickening_subset_open
    (isClosed_singleton (x := 0)).isOpen_compl (fun _ h => (spotBand_region h).1)
  obtain ⟨W₀, b⟩ := isCompact_spotBand.cthickening.exists_bound_of_continuousOn
    (f := ell) (fun x h => (contDiffAt_ell (m := 0) (hs h)).continuousAt.continuousWithinAt)
  refine ⟨ε / 3, W₀, fun W hw => ⟨by positivity, fun x hx y hy => ?_⟩⟩
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at hy
  have h := closedBall_subset_cthickening hx _ hy
  exact (stripX_iff (hs h)).mpr ((b y h).trans hw)

structure Costs (W A B : ℝ) : Prop where
  a : 0 < A
  b : 0 < B
  spot : ∀ z ∈ strip W, max ‖cutoff z‖ ‖fderiv ℝ cutoff z‖ ≤ B
  corr : ∀ q ∈ strip W ×ˢ closedBall 0 A, max ‖corr q‖ ‖fderiv ℝ corr q‖ ≤ B

theorem costs (W : ℝ) {A : ℝ} (h : 0 < A) : ∃ B, Costs W A B := by
  obtain ⟨x, hx⟩ := (kstrip W).exists_bound_of_continuousOn
    (cd_cutoff.continuous.prodMk (cd_cutoff.continuous_fderiv one_ne_zero)).continuousOn
  obtain ⟨y, hy⟩ := ((kstrip W).prod (isCompact_closedBall (0 : Z) A)).exists_bound_of_continuousOn
    (f := fun q => (corr q, fderiv ℝ corr q)) (fun q h =>
      ((cd_corr h.1).continuousAt.prodMk
        ((cd_corr h.1).continuousAt_fderiv one_ne_zero)).continuousWithinAt)
  exact ⟨max 1 (max x y), h, by positivity,
    fun z h => (hx z h).trans (le_max_of_le_right (le_max_left ..)),
    fun z h => (hy z h).trans (le_max_of_le_right (le_max_right ..))⟩

def scalar (a : ℝ) (L : Ten ℝ →L[ℝ] ℂ) (F : Z → Ten ℝ) (z : Z) :=
  cutoff z • L (F (scl a z))

structure Setup (W δ A B : ℝ) (K : Set (Mat 4 4)) (a : ℝ) (L : Ten ℝ →L[ℝ] ℂ)
    (d d' : Seed) (T : ℝ) (u : Z → ℝ) (F : Z → Ten ℝ) : Prop where
  tube : Tube δ W
  costs : Costs W A B
  norm : ‖L‖ ≤ 1
  ing : Ingredient d d' T K A u F

def speed (W A B : ℝ) := B * max 1 (A * exp W)

theorem scl_factor (a : ℝ) (hz : z ∈ strip W) :
    scl a = scale (rad (scl a z).1) ∘L scl (-ell z.1) := by
  rw [← exp_ell (scl_sh a (sh hz)).1]
  rw [ell_scl a (sh hz)]
  exact ContinuousLinearMap.ext fun y =>
    (by simpa using scl_add (a + ell z.1) (-ell z.1) y :
      scl a y = scl (a + ell z.1) (scl (-ell z.1) y))

namespace Setup

variable {δ A B a : ℝ} {K : Set (Mat 4 4)} {L : Ten ℝ →L[ℝ] ℂ}
    {d d' : Seed} {T : ℝ} {u : Z → ℝ} {F : Z → Ten ℝ}
    (h : Setup W δ A B K a L d d' T u F)
include h

theorem velocity (hz : z ∈ strip W) :
    ContDiffAt ℝ 1 (vel d'.1 a) z ∧ ‖vel d'.1 a z‖ ≤ B ∧
      ‖fderiv ℝ (vel d'.1 a) z‖ ≤ speed W A B := by
  have hs := scl_sh a (sh hz)
  let v := vPair d'.1
  let y (z : Z) := (z, v (scl a z))
  have cd := h.ing.cd_vPair _ hs
  have cy : ContDiffAt ℝ 1 y z :=
    contDiffAt_id.prodMk (cd.comp z (scl a).contDiff.contDiffAt)
  have cc : ContDiffAt ℝ 1 corr (y z) := cd_corr hz
  have m := h.ing.vPair_bound _ hs
  have vv : ‖v (scl a z)‖ ≤ A := (le_add_of_nonneg_right (norm_nonneg _)).trans m
  obtain ⟨n, b⟩ := max_le_iff.mp (h.costs.corr (y z) ⟨hz, mem_closedBall_zero_iff.mpr vv⟩)
  refine ⟨cc.comp z cy, n, ?_⟩
  have e := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk
    ((cd.differentiableAt one_ne_zero).hasFDerivAt.comp z (scl a).hasFDerivAt)
  have eq := ((cc.differentiableAt one_ne_zero).hasFDerivAt.comp z e).fderiv
  change fderiv ℝ (vel d'.1 a) z = _ at eq
  rw [eq]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul b ?_ (norm_nonneg _) h.costs.b.le)
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk, ContinuousLinearMap.norm_id]
  apply max_le_max_left
  generalize fderiv ℝ (vPair d'.1) (scl a z) = dv at *
  rw [scl_factor a hz, ← ContinuousLinearMap.comp_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul ((le_add_of_nonneg_left (norm_nonneg _)).trans m) (norm_scl ?_)
      (norm_nonneg _) h.costs.a.le)
  rw [abs_neg]
  exact (stripX_iff (sh hz).1).mp hz.1

theorem scalar_cd : ContDiff ℝ 1 (scalar a L F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z.1 ∈ spotBand
  · have nz : (scl a z).1 ≠ 0 := smul_ne_zero (exp_pos a).ne' (spotBand_region hz).1
    exact cd_cutoff.contDiffAt.smul
      (L.contDiff.contDiffAt.comp z ((h.ing.cd_F _ nz).comp z (scl a).contDiff.contDiffAt))
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually
      (isCompact_spotBand.isClosed.isOpen_compl.mem_nhds hz)] with x hx
    have : cutoff x = 0 := not_ne_iff.mp (fun ne => hx (support_spotIn ne))
    rw [scalar, this, zero_smul]

theorem slice : Slice shellP square (vel d'.1 a) (scalar a L F) where
  compact := isCompact_spotBand.prod kshellP
  small _ hz := (norm_le_rad _).trans (mem_spotBand.mp hz.1).2
  shell _ hz := hz.2
  cv _ hz := (h.velocity (h.tube.sub hz)).1
  cd := h.scalar_cd
  van z hz := by
    by_cases c : cutoff z = 0
    · rw [scalar, c, zero_smul]
    · have m := support_spotIn c
      have nz : (scl a z).1 ≠ 0 := smul_ne_zero (exp_pos a).ne' (spotBand_region m).1
      rw [scalar, h.ing.supp_F _ nz, map_zero, smul_zero]
      exact fun p => hz ⟨m, Icc_subset_Icc (by norm_num) (by norm_num) p⟩

theorem le_speed : B ≤ speed W A B :=
  le_mul_of_one_le_right h.costs.b.le (le_max_left ..)

theorem frame : Frame K (3 * speed W A B) δ shellP square (vel d'.1 a) (scalar a L F) := by
  have sp := h.costs.b.trans_le h.le_speed
  have le : speed W A B ≤ 3 * speed W A B := by linarith
  refine ⟨h.slice, by positivity,
    fun _ hz => (h.velocity (h.tube.sub hz)).2.1.trans (h.le_speed.trans le),
    fun _ hz => (h.velocity (h.tube.sub hz)).2.2.trans le, ?_⟩
  intro y R _ hr
  have close {z} (hz : z ∈ disk y R square) : y ∈ closedBall z.1 (3 * δ) := by
    rw [mem_closedBall, dist_comm]
    exact (mem_closedBall.mp hz.1).trans (by gcongr)
  by_cases ny : y ≠ 0
  swap
  · obtain ⟨w, nw⟩ := exists_ne (0 : V 4)
    exact ⟨_, h.ing.range _ nw, fun z hz => (ny (ne_stripX (h.tube.cover _ hz.2.1 (close hz)))).elim⟩
  refine ⟨_, h.ing.range _ (smul_ne_zero (exp_pos a).ne' ny), fun z hz => ?_⟩
  let S := closedBall z.1 (3 * δ) ×ˢ ({z.2} : Set (V 3))
  have sub : S ⊆ strip W := fun x hx =>
    ⟨h.tube.cover _ hz.2.1 hx.1, (show x.2 = z.2 from hx.2).symm ▸ hz.2.2⟩
  have cv : Convex ℝ S := (convex_closedBall ..).prod (convex_singleton _)
  have sy : (y, z.2) ∈ S := ⟨close hz, rfl⟩
  have sz : z ∈ S := ⟨mem_closedBall_self (by have := h.tube.pos; positivity), rfl⟩
  calc
    _ ≤ ‖vel d'.1 a z - vel d'.1 a (y, z.2)‖ := norm_fst_le _
    _ ≤ speed W A B * ‖z - (y, z.2)‖ := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun _ hx => (h.velocity (sub hx)).1.differentiableAt one_ne_zero)
      (fun _ hx => (h.velocity (sub hx)).2.2) sy sz
    _ ≤ speed W A B * (3 * R) := by
      gcongr
      simpa [← dist_eq_norm_sub, Prod.dist_eq] using mem_closedBall.mp hz.1
    _ = _ := by ring

def rate (W A B : ℝ) := B * A + (B * (exp W * A) + B * B * A)

theorem both_le (hz : z ∈ square) :
    ‖both (vel d'.1 a) (scalar a L F) z‖ ≤ rate W A B * ‖rhs d d' u (scl a z)‖ := by
  have ha := h.costs.a
  have hb := h.costs.b
  have hs := h.tube.sub hz
  have sh := scl_sh a (sh hs)
  have l x : ‖L x‖ ≤ ‖x‖ := (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h.norm)
  let Q := fderiv ℝ F (scl a z) (raw d'.1 (scl a z))
  let R := ‖rhs d d' u (scl a z)‖
  have b : ‖F (scl a z)‖ + ‖Q‖ ≤ A * R :=
    (h.ing.bound_F _ sh).trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le)
  have f := (l _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans b)
  have g := (l _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans b)
  obtain ⟨c, dc⟩ := max_le_iff.mp (h.costs.spot _ hs)
  have v := (h.velocity hs).2.1
  have ir : ‖(rad z.1)⁻¹‖ ≤ exp W := by
    rw [norm_of_nonneg (inv_nonneg.mpr ((exp_pos _).le.trans hs.1.1))]
    simpa [exp_neg] using one_div_le_one_div_of_le (exp_pos _) hs.1.1
  have e : stream (vel d'.1 a) (scalar a L F) z =
      cutoff z • ((rad z.1)⁻¹ • L Q) +
      fderiv ℝ cutoff z (vel d'.1 a z) • L (F (scl a z)) := by
    have de := ((cd_cutoff.differentiable one_ne_zero z).hasFDerivAt.smul
      (L.hasFDerivAt.comp z
        (((h.ing.cd_F _ sh.1).differentiableAt one_ne_zero).hasFDerivAt.comp z (scl a).hasFDerivAt))).fderiv
    change fderiv ℝ (scalar a L F) z = _ at de
    rw [stream, de]
    change cutoff z • L (fderiv ℝ F _ (scl a _)) + _ = _
    rw [push_vel _ _ hs, map_smul, map_smul]
    rfl
  rw [both, Prod.norm_mk, e]
  refine (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans ?_
  refine (add_le_add le_rfl (norm_add_le ..)).trans ?_
  simp only [scalar, norm_smul]
  calc
    _ ≤ B * (A * R) + (B * (exp W * (A * R)) + B * B * (A * R)) := by
      have d := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul dc v (norm_nonneg _) hb.le)
      gcongr
    _ = rate W A B * R := by unfold rate; ring

theorem moment (x : V 4) :
    mom (scalar a L F) x =
      L (spotIn x • (stressSeed d' - stressSeed d) (exp a • x)) := by
  change (∫ p, spotIn x • L (F (exp a • x, p))) = _
  rw [integral_smul, map_smul]
  by_cases hx : spotIn x = 0
  · rw [hx, zero_smul, zero_smul]
  have nx := smul_ne_zero (exp_pos a).ne' (spotBand_region (support_spotIn hx)).1
  have c : Continuous (fun p => F (exp a • x, p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (h.ing.cd_F (exp a • x, p) nx).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
  have i : Integrable (fun p => F (exp a • x, p)) volume :=
    c.integrable_of_hasCompactSupport (.intro kshellP fun p hp => h.ing.supp_F _ nx
      (fun r => hp (Icc_subset_Icc (by norm_num) (by norm_num) r)))
  rw [Pi.sub_apply, h.ing.moment _ nx, L.integral_comp_comm i]

end Setup

variable [DilationAPI] [GasAPI] [IngredientAPI] [StabilityAPI]

theorem gain : Gain := by
  intro d d' r N M hd hd' hm hp hn hM
  apply via_jump hn hM
  · filter_upwards [(out_snd hd.bound).mem, (out_snd hd'.bound).mem] with i h h'
    rcases h with ⟨_, h⟩
    rcases h' with ⟨_, h'⟩
    exact h'.1.sub h.1
  intro j L hL
  let l : Hy (Ten ℝ →L[ℝ] ℂ) := Complex.ofRealCLM ∘L L
  let a : Hy ℝ := log ((2 : ℝ) ^ j)
  obtain ⟨δ, W₀, tube⟩ := tube
  obtain ⟨W, g, K, k, s, A, p, T, u, F, hi, b⟩ := energy hd hd' hm hp W₀
  have ht := tube W g
  obtain ⟨B, c⟩ := costs W p
  have h : Ev (Setup W δ A B K a l d d' T u F) := by
    filter_upwards [hL, hi] with i hL hi
    refine ⟨ht, c, (ContinuousLinearMap.opNorm_comp_le ..).trans ?_, hi⟩
    refine (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (by intro; simp))).trans hL
  have chart : Charted K shellP (3 * speed W A B) δ square (vel d'.1 a) (scalar a l F) r := by
    refine ⟨k, s, kshellP, fun _ hz => ne_shellP hz, ht.pos, h.mono fun h => h.frame, ?_⟩
    have m : MeasurableSet square := (isCompact_spotBand.prod kshellP).measurableSet
    refine ((b a).lsubset (Eventually.of_forall fun _ => ht.sub)).ldomOn (· ∈ square)
      (Eventually.of_forall fun _ => ae_restrict_mem m) ?_
    intro z hz
    apply Budget.of_bound
    exact (Bound.of_le (Eventually.of_forall fun _ => norm_nonneg _)
      ((h.and hz).mono fun g => g.1.both_le g.2)).trans ((Bound.refl _).const_mul _)
  have e : Ev (mom (scalar a l F) = window (stressSeed d' - stressSeed d) j L) := by
    filter_upwards [h] with i h
    funext x
    rw [h.moment, show exp a = (2 : ℝ) ^ j from exp_log (by positivity)]
    rfl
  refine ⟨chart.mass.congr e, fun t bt =>
    (chart.translation (p := N ^ (-(1 / 20 : ℝ))) ?_ ?_ ?_).congr (e.mono fun e => congrArg (jump t) e)⟩
  · exact hn.mono fun h => rpow_pos_of_pos (one_pos.trans_le h) _
  · exact hn.mono fun h => rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  · filter_upwards [hn, bt] with i h g
    rw [← rpow_mul_natCast (zero_le_one.trans h)]
    norm_num
    simpa [rpow_neg_one] using g

public theorem smoothing : SmoothingAPI := interpolate gain

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.Gas.Smoothing.smoothing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Smoothing
