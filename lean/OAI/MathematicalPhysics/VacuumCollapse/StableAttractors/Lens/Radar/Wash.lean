module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLensScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Spacetime estimates and smoothing

Throughout the energy argument (L4–6).

* Using the weighted probe bounds (`Size`) to track `Robust` norms
* IBP and translation estimates
* `DB.weak_gap` and `ZB.gap_X`, gains for taking a half-period difference

Then averaging against a smooth kernel supported in a ball inside the
future cone. Also smoothing in time alone, using the same parameter domain
and measure. Think of washing a rough field with a spray, reaping derivative
bounds in the directions that are averaged over.

* `spray` takes any kernel in a fixed derivative-stable class `Seed`
* `principal_wash`: commuting through wave operator
* `size_wash_error`: quantitative change under smoothing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped Est Weigh PD Price VPrice

open ER
open Corner (rad)
open Robust (R br D Xn Z Weak pair Princip principal)
open MeasureTheory Topology
open Filter hiding principal
open scoped Accelerate FastAdditive Fly Real

/-! ## Spacetime norms

`Size` bounds are L² estimates in the measure weighted by ρ⁻³. We can
compare to the `Robust` norms since `R` and `rho` are equivalent.
For instance, `ZB.budget`: from an a priori `Z` norm, get probe
bounds for the field and its gradient. See `Basic` for the definitions. -/

lemma R_eq (k : ℝ) (x : Pt) :
    R k x = √((rad x ^ 2 + k⁻¹ ^ 2) / (1 + rad x ^ 2)) := by
  rw [Corner.rad, len_sq]
  rfl

lemma R_cont (k : ℝ) : Continuous (R k) := by
  have h := rad_cont.pow 2
  rw [funext (R_eq k)]
  exact ((h.add continuous_const).div (continuous_const.add h)
    (fun x => ne_of_gt (show 0 < 1 + rad x ^ 2 by positivity))).sqrt

lemma R_pos {k : ℝ} (hk : 0 < k) (x : Pt) : 0 < R k x := by
  rw [R_eq]
  positivity

variable (K : Scale)
local notation "k" => (K.val)

lemma R_share (x : ℋ Pt) :
    ordinary.Dom (rho k x) (R k x) ∧ ordinary.Dom (R k x) (rho k x) ∧
    Ev (0 < R k x) ∧ Ev (0 < rho k x) := by
  refine ⟨?_, ?_, Ev.all (R_pos K.pos _), rhoP K x⟩ <;>
    simp only [rho, R_eq] <;> weigh [rad_Ev x]

variable {K}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pd_cpt {f : Pt → E} (hf : Cpt f) (i : Fin 4) : Cpt (pd i f) :=
  ((Test.of_cpt hf).pd_right i).toCpt

section

variable {u v : ℋ (Pt → E)} {r s : ℋ ℝ} {w : ℋ ScalF}

lemma Size.of_norm (hu : Ev (Cpt u)) {a : ℋ ScalF} (ha : Ev (Continuous a))
    (h : K.g.Dom (n2 (fun x => a x • u x)) r)
    (scale : ∀ (x : ℋ Pt) (b : ℋ ℝ), K.g.Dom (a x • u x) (r * b) →
      K.g.Dom (u x) (w x * (√(rho k x)^3 * b))) :
    Size K u w := by
  have : K.g.LTwo volume (fun x => a x • u x) r := by
    refine Gauge.LTwo.of_norm2 ?_ h
    evt [hu, ha]
    exact norm2_int_sq ((ha.smul hu.smooth.continuous).memLp_of_hasCompactSupport
      hu.supp.smul_left)
  exact eventually_map.mpr (Eventually.mono this fun z => scale z.x z.b)

lemma Size.of_br (hu : Ev (Cpt u)) (h : K.g.Dom (br k u) r) :
    Size K u (fun _ => r) := by
  have hw : Ev (Continuous (fun x => (√(R k x)^3)⁻¹)) := by
    evt []
    refine ((R_cont _).sqrt.pow 3).inv₀ (fun x => ?_)
    have := R_pos K.pos x
    change √(R k x)^3 ≠ 0
    positivity
  exact Size.of_norm hu hw h fun x _ hx => by weigh [hx, R_share K x]

lemma DB.norm (h : DB K u r) : K.g.Dom (D k u) r := by
  apply Gauge.LTwo.norm2
  filter_upwards [Size.probe h] with z hz
  weigh! [hz, R_share K z.x]

lemma DB.of_D (hu : Ev (Cpt u)) (h : K.g.Dom (D k u) r) : DB K u r := by
  have hw : Ev (Continuous (fun x => √(R k x))) := Ev.all (R_cont _).sqrt
  exact Size.of_norm hu hw h fun x _ hx => by weigh [hx, R_share K x]

lemma XB.of_X (hu : Ev (Cpt u)) (h : K.g.Dom (Xn k u) r) : XB K u r := by
  have hw : Ev (Continuous (fun x => (√(R k x))⁻¹)) :=
    Ev.all ((R_cont _).sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (R_pos K.pos x)).ne')
  exact Size.of_norm hu hw h fun x _ hx => by weigh [hx, R_share K x]

lemma ZB.of_Z (hu : Ev (Cpt u)) (h : K.g.Dom (Z k u) r) : ZB K u r := by
  have nn (i : Fin 4) [Cur] : 0 ≤ Xn k (StableAttractors.pd i u) := Real.sqrt_nonneg _
  have nn₀ : ∀ [Cur], 0 ≤ br k u := Real.sqrt_nonneg _
  have hs i [Cur] := Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)
  refine ⟨Size.of_br hu (h.mono_left ?_), Size.tuple fun i =>
    XB.of_X (u := StableAttractors.pd i u) (hu.mono fun h => pd_cpt h i) (h.mono_left ?_)⟩
  · evt []
    unfold Z
    price! only [nn₀, nn 0, hs 0]
  · evt []
    unfold Z
    price! only [nn₀, nn i, hs i]

lemma ZB.budget (hu : Ev (Cpt u)) : ZB K u (Z k u) :=
  ZB.of_Z hu .refl

lemma ZB.nH1 (h : ZB K u r) : K.g.Dom (Robust.nH1 u) r := by
  unfold Robust.nH1
  refine Gauge.Dom.add (Gauge.LTwo.norm2 ?_) (Gauge.Dom.sum _ fun i _ =>
    Gauge.LTwo.norm2 ?_)
  · filter_upwards [h.val.probe] with z hz
    weigh! [hz, radial K z.x]
  · filter_upwards [Size.probe (h.pd i)] with z hz
    weigh! [hz, radial K z.x]

/-! ### Monotonicity -/

omit [NormedSpace ℝ E] in
lemma DB.raise (h : DB K u r) (le : K.g.Dom r s) : DB K u s :=
  h.mono fun _ => by weigh [le]

omit [NormedSpace ℝ E] in
lemma XB.raise (h : XB K u r) (le : K.g.Dom r s) : XB K u s :=
  h.mono fun _ => by weigh [le]

lemma ZB.raise (h : ZB K u r) (le : K.g.Dom r s) : ZB K u s :=
  ⟨h.val.mono (fun _ => le), h.grad.raise le⟩

lemma ZB.congr (h : ZB K u r) (he : Ev (u = v)) : ZB K v r :=
  ⟨h.val.congr he, h.grad.congr (he.mono fun e => congrArg grad4 e)⟩

lemma ZB.sub (h : ZB K u r) (h' : ZB K v r)
    (hu : Ev (Smooth u)) (hv : Ev (Smooth v)) :
    ZB K (u - v) r := by
  refine ⟨h.val.sub h'.val, (h.grad.sub h'.grad).congr ?_⟩
  evt [hu, hv]
  funext x i
  exact (pd_sub i ((hu x).diff le_top) ((hv x).diff le_top)).symm

end

/-! ## Integration by parts -/

section

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Pt → E} {g : Pt → F}

lemma int_cpt (hf : Cpt f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.supp

lemma bil_cpt (L : E →L[ℝ] F →L[ℝ] G) (hf : Cpt f) (hg : Smooth g) :
    Cpt (fun x => L (f x) (g x)) :=
  ((Test.of_cpt hf).point_of (by intro; est [smooth_cpt hf])
    (fun _ h => by simp [h])).toCpt

lemma parts (L : E →L[ℝ] F →L[ℝ] G) (hf : Cpt f) (hg : Smooth g) (i : Fin 4) :
    ∫ x, L (f x) (pd i g x) = - ∫ x, L (pd i f x) (g x) :=
  integral_bilinear_fderiv_right_eq_neg_left_of_integrable (v := axis Pt i)
    (int_cpt (bil_cpt L (pd_cpt hf i) hg)) (int_cpt (bil_cpt L hf (hg.pd' i)))
    (int_cpt (bil_cpt L hf hg))
    (fun x _ => (smooth_cpt hf x).diff le_top) (fun x _ => (hg x).diff le_top)

end

section

variable {u v w : TenF}

lemma dot_cpt (hu : Cpt u) (hv : Cpt v) : Cpt (fun x => u x ⬝ᵥ v x) :=
  bil_cpt (dotCLM IdS) hu (smooth_cpt hv)

lemma pair_int (hu : Cpt u) (hv : Cpt v) : Integrable (fun x => u x ⬝ᵥ v x) :=
  int_cpt (dot_cpt hu hv)

lemma pair_flip (u v : TenF) : pair u v = pair v u :=
  integral_congr_ae (Eventually.of_forall fun x => dotProduct_comm (u x) (v x))

lemma pair_sub (hu : Cpt u) (hv : Cpt v) (hw : Cpt w) :
    pair (u - v) w = pair u w - pair v w := by
  change (∫ x, (u x - v x) ⬝ᵥ w x) = _
  simp only [sub_dotProduct]
  exact integral_sub (pair_int hu hw) (pair_int hv hw)

lemma pair_sub_right (hu : Cpt u) (hv : Cpt v) (hw : Cpt w) :
    pair u (v - w) = pair u v - pair u w := by
  rw [pair_flip, pair_sub hv hw hu, pair_flip v, pair_flip w]

lemma pair_divergence {u : Pt → Four Val} (hu : Cpt u) (hv : Cpt v) :
    pair (divergence u) v = ∑ i, - pair (fun x => u x i) (pd i v) := by
  let w (i : Fin 4) (x : Pt) := u x i
  have hw (i : Fin 4) : Cpt (w i) :=
    ((Test.of_cpt hu).point_of (by intro; unfold w; est [smooth_cpt hu])
      (by intro x h; unfold w; rw [h]; rfl)).toCpt
  change (∫ x, (∑ i, pd i (w i) x) ⬝ᵥ v x) = _
  simp only [sum_dotProduct]
  refine (integral_finsetSum _ (fun i _ => pair_int (pd_cpt (hw i) i) hv)).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (neg_eq_iff_eq_neg.mpr (parts (dotCLM IdS) (hw i) (smooth_cpt hv) i)).symm

lemma pair_shift (u v : TenF) (y : Pt) :
    pair (fun x => u (x - y)) v = pair u (fun x => v (x - -y)) := by
  simpa only [sub_neg_eq_add, sub_add_cancel] using!
    (integral_sub_right_eq_self (μ := volume) (fun x => u x ⬝ᵥ v (x + y)) y)

end

/-! ## Controlling weak norms -/

section

variable {r s : ℋ ℝ}

lemma cell_pair {u v : ℋ TenF}
    (h : ∀ᶠ z in cell K,
      K.g.Dom (u z.x ⬝ᵥ v z.x) (r / rho k z.x ^ 3 * z.b ^ 2)) :
    K.g.Dom (pair u v) r := by
  rw [cell, eventually_map] at h
  apply Gauge.OneProbe.integral
  filter_upwards [h] with z h
  apply h.trans
  weigh! [rhoP K z.x]

lemma pair_DX {u v : ℋ TenF} (hu : DB K u r) (hv : XB K v s) :
    K.g.Dom (pair u v) (r * s) := by
  apply cell_pair
  filter_upwards [hu, hv] with z hz hz'
  est
  weigh

lemma Size.weak {u : ℋ TenF}
    (hu : Size K u (fun x => r / rho k x ^ 3)) :
    Weak K u r := by
  intro v hv
  apply cell_pair
  filter_upwards [hu, (ZB.budget (K := K) hv).val] with z h₁ h₂
  est
  weigh

/-- Divergence is weakly controlled by the field's `D` norm itself. -/
lemma weak_divergence {u : ℋ (Pt → Four Val)}
    (hu : Ev (Cpt u)) (h : DB K u r) :
    Weak K (divergence u) r := by
  intro v hv
  apply reshape
  · evt [hu, hv]
    exact pair_divergence hu hv
  exact .sum _ fun i _ => (pair_DX (Size.coord h i) ((ZB.budget hv).pd i)).neg

end

/-! ## Translation estimates -/

lemma sub_distance [CompleteSpace E] {f : Pt → E} (hf : Smooth f) (x d : Pt) :
    f x - f (x - d) = ∫ t in Set.Ioc (0 : ℝ) 1, ∑ i, d i • pd i f (x - t • d) := by
  let f' (t : ℝ) := ∑ i, d i • pd i f (x - t • d)
  have hct : Continuous f' :=
    Smooth.contDiff (u := f') (by intro; unfold f'; est) |>.continuous
  have hd (t : ℝ) : HasDerivAt (fun t => f x - f (x - t • d)) (f' t) t := by
    have h : HasDerivAt (fun t : ℝ => x - t • d) (-d) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_sub x
    have hh := ((hf _).diff le_top).hasFDerivAt.comp_hasDerivAt t h
    rw [map_neg, fderiv_eq_sum] at hh
    simpa only [neg_neg] using! hh.const_sub (f x)
  simpa only [intervalIntegral.integral_of_le zero_le_one, f', one_smul, zero_smul, sub_zero,
    sub_self] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hct.intervalIntegrable 0 1)).symm

section

variable {u : ℋ (Pt → E)} {r : ℋ ℝ} {w : ℋ ScalF}

section

omit [NormedSpace ℝ E]

/-- The weight `w` may absorb any change of radius under the shift. -/
lemma Size.translate (h : Size K u w) (y : ℋ Pt) :
    ∀ᶠ z in cell K,
      K.g.Dom (u (z.x-y))
        (w (z.x-y) * √(rho k (z.x-y))^3 / √(rho k z.x)^3 * z.b) := by
  have e : Ev (MeasurePreserving (fun x => x-y) volume volume) :=
    Ev.all (measurePreserving_sub_right ..)
  rw [cell, eventually_map]
  filter_upwards [(LProbe.tendsto_mp e).eventually h.probe] with z hz
  change K.g.Dom (u (z.x-y)) (w (z.x-y) * _) at hz
  change K.g.Dom (u (z.x-y))
    (w (z.x-y) * √(rho k (z.x-y))^3 / √(rho k z.x)^3 * (√(rho k z.x)^3 * z.b))
  weigh [hz, rhoP K z.x]

lemma Size.shift {y : ℋ Pt} (h : Size K u w) (hy : K.g.Dom y k⁻¹) :
    Size K (fun x => u (x-y)) (fun x => w (x-y)) := by
  filter_upwards [h.translate y] with z hz
  exact hz.trans (by weigh [hy, rho_shift K z.x y])

variable (K) in
lemma half_vec : K.g.Dom (X.cons (π / k) (0 : X 3)) k⁻¹ :=
  Gauge.Dom.cons (by weigh) .zero

lemma Size.slide (h : Size K u w) : Size K (slide k u) (slide k w) :=
  h.shift (half_vec K)

lemma XB.shift {y : ℋ Pt} (h : XB K u r) (hy : K.g.Dom y k⁻¹) :
    XB K (fun x => u (x-y)) r :=
  (Size.shift h hy).mono fun x => by weigh! [hy, rho_shift K x y]

lemma XB.slide (h : XB K u r) : XB K (slide k u) r :=
  h.shift (half_vec K)

lemma DB.shift {y : ℋ Pt} (h : DB K u r) (hy : K.g.Dom y k⁻¹) :
    DB K (fun x => u (x-y)) r :=
  (Size.shift h hy).mono fun x => by weigh! [hy, rho_shift K x y]

lemma DB.slide (h : DB K u r) : DB K (slide k u) r :=
  h.shift (half_vec K)

end

lemma ZB.slide (h : ZB K u r) : ZB K (slide k u) r :=
  ⟨h.val.slide, h.grad.slide.congr (by
    evt []
    funext x i
    exact congrFun (pd_slide ..).symm x)⟩

lemma ZB.gap (h : ZB K u r) (hu : Ev (Smooth u)) :
    ZB K (gap k u) r :=
  h.sub h.slide hu (hu.mono fun hu => slide_smooth k hu)

/-- Stability under averaging (probe version of Minkowski).
`p`: any almost everywhere condition on the parameter.
The weight `w` must not depend on it. -/
lemma size_mean {α : Type} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℋ (α → Pt → E)}
    (hm : Ev (Continuous (Function.uncurry f)))
    (hw : Ev (Continuous w))
    {p : ℋ (α → Prop)} (hp : Ev (∀ᵐ z ∂μ, p z))
    (h : ∀ z : ℋ α, Ev (p z) → Size K (f z) w) :
    Size K (fun x => ∫ z, f z x ∂μ) w := by
  let g : ℋ ScalF := fun x => w x * √(rho k x)^3
  have hg : Ev (AEStronglyMeasurable g volume) :=
    hw.mono fun h => (h.mul ((rho_cont _).sqrt.pow _)).aestronglyMeasurable
  have e (u : ℋ (Pt → E)) : Size K u w ↔
      ∀ᶠ z in lProbe volume, K.g.Dom (u z.x) (g z.x * z.b) := by
    simp only [Size, cell, eventually_map, g, mul_assoc]
  apply (e _).mpr
  exact LProbe.mean (hm.mono fun h => h.aestronglyMeasurable) hg
    ((LProbe.ae hp).mono fun z hz => (e _).mp (h _ hz))

variable [CompleteSpace E]

/-- Gain the shift size over a bound on translated gradients, by
averaging along a segment. -/
lemma size_diff {y : ℋ Pt} (hu : Ev (Smooth u)) (hy : K.g.Dom y r)
    (hw : Ev (Continuous w))
    (hg : ∀ z : ℋ Pt, K.g.Dom z r → Size K (fun x => grad4 u (x - z)) w) :
    Size K (fun x => u x - u (x-y)) (fun x => r * w x) := by
  let f : ℋ (ℝ → Pt → E) :=
    fun t x => ∑ i, y i • pd i u (x - t • y)
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have e : Ev ((fun x => ∫ t, f t x ∂μ) = fun x => u x - u (x-y)) :=
    hu.mono fun hu => funext fun x => (sub_distance hu x y).symm
  refine Size.congr (size_mean (p := fun t => t ∈ Set.Ioc 0 1) ?_ ?_ ?_ ?_) e
  · evt [hu]
    apply Smooth.contDiff _ |>.continuous
    intro; unfold f Function.uncurry; est
  · exact hw.mono fun h => continuous_const.mul h
  · exact Ev.all (ae_restrict_mem measurableSet_Ioc)
  intro t ht
  change Ev (0 < t ∧ t ≤ 1) at ht
  have hy' : K.g.Dom (t • y) r := by weigh [hy, ht]
  filter_upwards [hg _ hy'] with p hp
  unfold f
  est
  weigh

variable (K) in
lemma x_cont (r : ℋ ℝ) : Ev (Continuous (fun x => r / rho k x)) :=
  Ev.all (continuous_const.div (rho_cont _) fun _ => (rho_pos K.pos _).ne')

variable (K) in
lemma d_cont (r : ℋ ℝ) : Ev (Continuous (fun x => r / rho k x ^ 2)) :=
  Ev.all (continuous_const.div ((rho_cont _).pow _) fun _ =>
    pow_ne_zero _ (rho_pos K.pos _).ne')

lemma ZB.shift_X {y : ℋ Pt} (h : ZB K u r) (hu : Ev (Smooth u)) (hy : K.g.Dom y k⁻¹) :
    XB K (fun x => u x - u (x-y)) (k⁻¹ * r) :=
  (size_diff hu hy (x_cont K r) (fun _ hz => h.grad.shift hz)).mono
    fun _ => by simp only [← mul_div_assoc]; exact .refl

lemma ZB.gap_X (h : ZB K u r) (hu : Ev (Smooth u)) :
    XB K (Radar.gap k u) (k⁻¹ * r) :=
  h.shift_X hu (half_vec K)

/-- Taking the half-period difference weakens the energy-dual size
by one inverse frequency relative to the `D` size. -/
lemma DB.weak_gap {f : ℋ TenF} (hf : DB K f r) (hc : Ev (Cpt f)) :
    Weak K (gap k f) (k⁻¹ * r) := by
  intro v hv
  have hg := (ZB.budget hv).shift_X (hv.mono fun h => smooth_cpt h) (half_vec K).neg
  apply Gauge.Dom.trans
  · refine (pair_DX hf hg).congr ?_
    evt [hc, hv]
    rw [gap, pair_sub hc (slide_cpt k hc) hv]
    let y := X.cons (π / k) (0 : X 3)
    exact (pair_sub_right hc hv (translate_cpt hv (-y))).trans
      (congrArg _ (pair_shift f v y).symm)
  weigh

end

/-! ## Smoothing: parameter space, kernels, and directions

We always use the same parameter measure, whether averaging in
spacetime or just in time.
-/

/-- Parameter integration domain, contained in the positive time cone. -/
def bag : Set Pt := Metric.closedBall (X.cons (1/2) 0) (1/8)

lemma bag_compact : IsCompact bag := isCompact_closedBall ..

def bagMeasure : Measure Pt := volume.restrict bag

instance : IsFiniteMeasure bagMeasure :=
  isFiniteMeasure_restrict.mpr bag_compact.measure_lt_top.ne

lemma bag_ae : ∀ᵐ y ∂bagMeasure, y ∈ bag :=
  ae_restrict_mem bag_compact.measurableSet

/-- A convolution kernel (need not have mass one). -/
structure Seed where
  val : ScalF
  reg : Smooth val
  van : ∀ {y}, y ∉ bag → val y = 0

instance : CoeFun Seed fun _ => ScalF := ⟨Seed.val⟩

namespace Seed

variable (u : Seed)

lemma cpt : Cpt u :=
  ⟨u.reg.contDiff, HasCompactSupport.of_support_subset_isCompact bag_compact
    (fun _ hx => by_contra fun h => hx (u.van h))⟩

def diff (i : Fin 4) : Seed where
  val := pd i u
  reg := u.reg.pd' i
  van := by
    intro y hy
    have off : ⇑u =ᶠ[𝓝 y] fun _ => 0 :=
      (bag_compact.isClosed.isOpen_compl.eventually_mem hy).mono fun _ => u.van
    exact (pd_congr_ev i off).self_of_nhds.trans (pd_const ..)

def diffs : List (Fin 4) → Seed
  | [] => u
  | i :: w => (diffs w).diff i

lemma integral (f : Pt → E) :
    ∫ y, u y • f y ∂bagMeasure = ∫ y, u y • f y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h =>
    by rw [u.van h, zero_smul]

end Seed

@[scoped est] lemma reg_seed (u : Seed) (y) : CAt ⊤ u.val y := u.reg y

lemma kernel_exists : ∃ u : Seed, (∫ y, u y) = 1 := by
  let f : ContDiffBump (X.cons (1/2) 0 : Pt) :=
    ⟨1/16, 1/8, by norm_num, by norm_num⟩
  refine ⟨⟨_, smooth_of f.contDiff_normed, ?_⟩, f.integral_normed⟩
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  rwa [f.tsupport_normed_eq]

/-- Fixed normalized smoothing kernel. -/
def kernel : Seed := kernel_exists.choose

lemma kernel_int : HasIntegral bagMeasure kernel 1 :=
  ⟨(int_cpt kernel.cpt).integrableOn,
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hx => kernel.van hx)).trans kernel_exists.choose_spec⟩

/-- Choose averaging in spacetime or just in time. -/
inductive Window
  | full
  | time

/-- Projection according to the averaging window. -/
def send : Window → Pt → Pt
  | .full, y => y
  | .time, y => X.cons (y 0) 0

@[scoped est] lemma reg_send (b : Window) (y : Pt) : CAt ⊤ (send b) y := by
  cases b
  · change CAt _ (fun y => y) _
    est
  · change CAt _ (fun y : Pt => X.cons (y 0) 0) _
    est

lemma pd_send {b : Window} {i : Fin 4} (h : b = .full ∨ i = 0) (y : Pt) :
    pd i (send b) y = axis Pt i := by
  cases b
  · exact pd_id ..
  · rcases h with h | rfl
    · contradiction
    change pd 0 (fun z : Pt => X.cons (z 0) 0) y = _
    pdiff
    funext j
    cases j using Fin.cases <;> simp

lemma send_bounds {y} (hy : y ∈ bag) (b : Window) :
    ‖send b y‖ ≤ 1 ∧ 1/4 ≤ send b y 0 := by
  have h : ‖y‖ ≤ 1 ∧ 1/4 ≤ y 0 := by
    let c : Pt := X.cons (1/2) 0
    have hc : ‖c‖ = 1/2 := by rw [X.norm_cons]; norm_num
    have h₀ : c 0 = 1/2 := rfl
    change y ∈ Metric.closedBall c (1/8) at hy
    vprice only [hy, hc, h₀]
  cases b
  · exact h
  · rw [send, X.norm_cons]
    exact ⟨max_le ((norm_le_pi_norm y 0).trans h.1) (by simp), h.2⟩

/-! ### Smoothing calculus -/

section

variable (b : Window) (h : ℝ) (u : Seed) {f : Pt → E}

/-- Average translates. In particular, use `kernel` to wash a field. -/
def spray (f : Pt → E) (x : Pt) : E :=
  ∫ y, u y • f (x - h • send b y) ∂bagMeasure

lemma pd_rsmul (s : ℝ) (f : Pt → E) (i : Fin 4) (x : Pt) :
    pd i (fun y => s • f y) x = s • pd i f x := by
  change fderiv ℝ (s • f) x _ = _
  rw [fderiv_const_smul_field]
  rfl

lemma spray_zero (x : Pt)
    (hz : ∀ y ∈ bag, f (x - h • send b y) = 0) : spray b h u f x = 0 :=
  (integral_congr_ae (g := fun _ => 0) (bag_ae.mono fun y hy => by
    change u y • _ = 0
    rw [hz y hy, smul_zero])).trans (integral_zero ..)

private lemma send_pd (x y : Pt) (hf : Smooth f) (i : Fin 4) (hi : b = .full ∨ i = 0) :
    pd i (fun z => f (x - h • send b z)) y =
      -(h • pd i f (x - h • send b y)) := by
  have hr : CAt ⊤ (fun z => x - h • send b z) y := by est
  rw [pd_chain i ((hf _).diff le_top) (hr.diff le_top)]
  pdiff
  rw [pd_send hi, zero_sub, map_neg, map_smul]
  rfl

variable {h} in
/-- Transfer a derivative to the kernel; pay a factor inverse length. -/
lemma spray_pd (hh : h ≠ 0) (hf : Smooth f)
    (i : Fin 4) (hi : b = .full ∨ i = 0) (x : Pt) :
    spray b h u (pd i f) x = h⁻¹ • spray b h (u.diff i) f x := by
  rw [← smul_right_inj hh, smul_inv_smul₀ hh]
  have hg : Smooth (fun y => f (x - h • send b y)) := by intro; est
  have e := parts (ContinuousLinearMap.lsmul ℝ ℝ) u.cpt hg i
  change (∫ y, u y • pd i _ y) = -(∫ y, pd i u y • f _) at e
  simp only [send_pd b h _ _ hf i hi, smul_neg, smul_comm (u _) h, integral_neg,
    integral_smul, neg_inj] at e
  rw [spray, spray, u.integral, (u.diff _).integral]
  exact e

variable [CompleteSpace E]

private lemma spray_jet (hf : Smooth f) (x : Pt) :
    IntJet ⊤ bagMeasure (fun x y => u y • f (x - h • send b y)) x :=
  intJet_compact bag_compact (fun _ _ => by
    unfold Function.uncurry
    est)

lemma spray_smooth (hf : Smooth f) : Smooth (spray b h u f) :=
  fun x => (spray_jet b h u hf x).reg

lemma spray_int (hf : Smooth f) (x : Pt) :
    HasIntegral bagMeasure (fun y => u y • f (x - h • send b y)) (spray b h u f x) :=
  ⟨(spray_jet b h u hf x).int [] le_top, rfl⟩

lemma pd_spray (hf : Smooth f) (i : Fin 4) :
    pd i (spray b h u f) = spray b h u (pd i f) := by
  funext x
  apply ((spray_jet b h u hf x).pds [i] le_top).trans
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change pd i (fun z => u y • f (z - h • send b y)) x = _
  rw [pd_rsmul]
  simp only [pd, sub_eq_add_neg, fderiv_comp_add_right]

variable {h} in
lemma pds_spray (hh : h ≠ 0) (hf : Smooth f)
    (w : List (Fin 4)) (hw : ∀ i ∈ w, b = .full ∨ i = 0) :
    pds w (spray b h u f) = fun x => h⁻¹ ^ w.length • spray b h (u.diffs w) f x := by
  induction w with
  | nil => simp [Seed.diffs]
  | cons i w ih =>
    rw [pds_cons, ih (fun j hj => hw _ (List.mem_cons_of_mem _ hj))]
    funext x
    rw [pd_rsmul, pd_spray _ _ _ hf, spray_pd _ _ hh hf _ (hw i List.mem_cons_self),
      smul_smul, List.length_cons, pow_succ]
    rfl

lemma wash_difference (hf : Smooth f) (x : Pt) :
    f x - spray b h kernel f x =
      ∫ y, kernel y • (f x - f (x - h • send b y)) ∂bagMeasure := by
  simp only [smul_sub]
  rw [((kernel_int.smul_right (f x)).sub (spray_int b h kernel hf x)).eq, one_smul]

lemma spray_cpt (hf : Cpt f) : Cpt (spray b h u f) where
  smooth := (spray_smooth b h u (smooth_cpt hf)).contDiff
  supp := by
    have hc : Continuous (fun p : Pt × Pt => p.1 + h • send b p.2) :=
      (Smooth.contDiff (by intro; est)).continuous
    refine HasCompactSupport.of_support_subset_isCompact
      ((hf.supp.prod bag_compact).image hc) ?_
    intro x hx
    by_contra hn
    refine hx (spray_zero b h u x fun y hy => image_eq_zero_of_notMem_tsupport fun hm => ?_)
    exact hn ⟨(_, y), ⟨hm, hy⟩, sub_add_cancel ..⟩

/-- Past stays clear, since reading from further back. -/
lemma Test.spray {τ : ScalF} {M : ℝ} (hf : Test τ f) (hc : ClockOK M τ) (hh : 0 ≤ h) :
    Test τ (spray b h u f) := by
  refine .make (spray_cpt b h u hf.toCpt) hc.continuous fun x hx =>
    spray_zero b h u x fun y hy => ?_
  apply hf.van
  refine lt_of_le_of_lt (hc.mono ?_) hx
  rw [sub_sub_cancel, Pi.sub_apply, sub_sub_cancel, Pi.smul_apply, smul_eq_mul,
    mul_left_comm, norm_smul, Real.norm_of_nonneg hh]
  apply mul_le_mul_of_nonneg_left _ hh
  price only [send_bounds hy b]

end

/-! ## Pairing a smoothed field -/

private lemma pair_wash_left {f g : TenF} (hf : Cpt f) (hg : Cpt g)
    (b : Window) (h : ℝ) :
    pair (spray b h kernel f) g =
      ∫ y, kernel y * pair (fun x => f (x - h • send b y)) g ∂bagMeasure := by
  let a (x y : Pt) := (kernel y • f (x - h • send b y)) ⬝ᵥ g x
  have hi : Integrable (Function.uncurry a) (volume.prod bagMeasure) := by
    have hreg : Smooth (Function.uncurry a) := by
      intro
      unfold a Function.uncurry
      est [smooth_cpt hf, smooth_cpt hg]
    apply hreg.contDiff.continuous.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (hg.supp.prod bag_compact) ?_
    rintro ⟨x, y⟩ (hne : (kernel y • _) ⬝ᵥ g x ≠ 0)
    constructor
    · by_contra h
      exact hne (by rw [image_eq_zero_of_notMem_tsupport h, dotProduct_zero])
    · by_contra h
      exact hne (by rw [kernel.van h, zero_smul, zero_dotProduct])
  calc
    _ = ∫ x, ∫ y, a x y ∂bagMeasure :=
      integral_congr_ae (Eventually.of_forall fun x =>
        ((spray_int b h kernel (smooth_cpt hf) x).clm ((dotCLM IdS).flip (g x))).eq.symm)
    _ = _ := by
      rw [integral_integral_swap hi]
      simp only [a, smul_dotProduct, smul_eq_mul, integral_const_mul]
      rfl

lemma pair_wash {f g : TenF} (hf : Cpt f) (hg : Cpt g)
    (b : Window) (h : ℝ) :
    pair (spray b h kernel f) g = pair f (spray b (-h) kernel g) := by
  rw [pair_flip f, pair_wash_left hf hg, pair_wash_left hg hf]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [pair_shift f g, pair_flip f, neg_smul]

/-! ## Pointwise control after smoothing all variables -/

omit [NormedSpace ℝ E] in
private lemma n2_affine (f : Pt → E) (x : Pt) (h : ℝ) :
    n2 (fun y => f (x - h • y)) = h⁻¹ ^ 2 * n2 f := by
  unfold n2 norm2
  rw [volume.integral_comp_smul (fun z => ‖f (x-z)‖ ^ 2) h,
    integral_sub_left_eq_self (fun z => ‖f z‖ ^ 2)]
  have hr : Module.finrank ℝ Pt = 2*2 := by norm_num [Pt, X]
  rw [hr, ← inv_pow, pow_mul, abs_of_nonneg (sq_nonneg _),
    smul_eq_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

/-- Pointwise bound after full averaging, in terms of unweighted L². -/
lemma spray_bound {f : Pt → E} {h : ℝ} (hh : h ≠ 0) (u : Seed) (hf : Cpt f) (x : Pt) :
    ‖spray .full h u f x‖ ≤ n2 u * (h⁻¹ ^ 2 * n2 f) := by
  rw [← n2_affine f x h, spray, u.integral]
  let e := (Homeomorph.smulOfNeZero h hh).trans (Homeomorph.subLeft x)
  apply norm_integral_le_norm2_mul
    (u.cpt.smooth.continuous.memLp_of_hasCompactSupport u.cpt.supp)
    ((hf.smooth.continuous.comp e.continuous).memLp_of_hasCompactSupport
      (hf.supp.comp_homeomorph e))
  exact Eventually.of_forall fun _ => norm_smul_le ..

/-! ## Commuting operators through smoothing -/

section

variable [CompleteSpace E] {h : ℝ} {f : Pt → E}

private lemma principal_term {g : Pt → ℝ}
    (hh : h ≠ 0) (hf : Smooth f) (hg : Smooth g) (x : Pt) (i : Fin 4) :
    HasIntegral bagMeasure
      (fun y =>
        kernel y • pd i (fun z => g z • f z) (x - h • y) +
        h⁻¹ • pd i kernel y • (g x - g (x - h • y)) • f (x - h • y))
      (g x • spray .full h kernel (pd i f) x) := by
  have hgf : Smooth (fun z => g z • f z) := by intro; est
  have d := spray_int .full h kernel (hgf.pd' i) x
  rw [spray_pd _ _ hh hf i (.inl rfl)]
  rw [spray_pd _ _ hh hgf i (.inl rfl)] at d
  have d₁ := (spray_int .full h (kernel.diff i) hf x).smul h⁻¹ |>.smul (g x)
  have d₂ := (spray_int .full h (kernel.diff i) hgf x).smul h⁻¹
  have e := d.add (d₁.sub d₂)
  rw [add_sub_cancel] at e
  refine e.congr (Eventually.of_forall fun y => ?_)
  dsimp only [send]
  rw [sub_smul, smul_sub, smul_sub, smul_comm (g x) h⁻¹, smul_comm (g x)]
  rfl

/-- Commuting a variable-coefficient wave operator through the spray.
Move from nondivergence to divergence form, so the commutator costs
only one derivative of `f`: use the kernel to absorb the other one,
paid for by the difference in coefficients. -/
lemma principal_wash {g : Princip} (hh : h ≠ 0) (hf : Smooth f)
    (hg : Smooth g) (x : Pt) :
    principal g (spray .full h kernel f) x =
      ∫ y, kernel y • Robust.divPrincipal g f (x - h • y) +
        ∑ i, ∑ j, h⁻¹ • pd i kernel y •
          (g x i j - g (x - h • y) i j) • pd j f (x - h • y) ∂bagMeasure := by
  unfold principal Robust.divPrincipal
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, pds_cons, pds_nil]
  apply Eq.symm
  refine (HasIntegral.sum fun i _ => HasIntegral.sum fun j _ => ?_).eq
  rw [pd_spray _ _ _ hf, pd_spray _ _ _ (hf.pd' j)]
  exact principal_term (g := fun z => g z i j) hh (hf.pd' j) (by intro; est) x i

lemma advect_wash (v : Pt) (hf : Smooth f) (x : Pt) (z : E) :
    (∑ i, v i • pd i (spray .full h kernel f) x) - z =
      ∫ y, kernel y • ((∑ i, v i • pd i f (x - h • y)) - z) ∂bagMeasure := by
  simp only [pd_spray _ _ _ hf]
  have h₁ := HasIntegral.sum (s := Finset.univ)
    (fun i _ => (spray_int .full h kernel (hf.pd' i) x).smul (v i))
  have h₂ := kernel_int.smul_right z
  rw [one_smul] at h₂
  rw [← (h₁.sub h₂).eq]
  simp only [send, smul_sub, Finset.smul_sum, smul_comm (kernel _)]

lemma send_time_tail (x y : Pt) (h : ℝ) (i : Fin 3) :
    (x - h • send .time y) i.succ = x i.succ := by
  simp [send]

lemma turn_spray (h : ℝ) (u : Seed) (hf : Smooth f) (m : Rot) :
    turn m (spray .time h u f) = spray .time h u (turn m f) := by
  funext x
  unfold turn rotT rot
  simp only [pd_spray _ _ u hf]
  rw [← ((spray_int _ h u (hf.pd' _) x).smul _ |>.sub
    ((spray_int _ h u (hf.pd' _) x).smul _)).eq]
  unfold spray
  simp only [smul_sub, send_time_tail, smul_comm (u _)]

end

/-! ## Wash estimates -/

@[scoped est] lemma dom_seed {G : Gauge} (u : Seed) (y : ℋ Pt) : G.Dom (u y) 1 := by
  obtain ⟨C, hC⟩ := u.cpt.supp.exists_bound_of_continuous u.cpt.smooth.continuous
  have e : Ev (‖u y‖ ≤ C) := Ev.all (hC y)
  weigh [e]

section
variable {f : ℋ (Pt → E)} {w : ℋ ScalF}

lemma dom_send {y : ℋ Pt} (hy : Ev (y ∈ bag)) (b : Window) (h : ℋ ℝ) :
    K.g.Dom (h • send b y) h := by
  have e : Ev (‖send b y‖ ≤ 1) := hy.mono fun hy => (send_bounds hy b).1
  weigh [e]

lemma size_bag {f : ℋ (Pt → Pt → E)} (hc : Ev (Continuous (Function.uncurry f)))
    (hw : Ev (Continuous w))
    (hy : ∀ y : ℋ Pt, Ev (y ∈ bag) → Size K (f y) w) :
    Size K (fun x => ∫ y, f y x ∂bagMeasure) w :=
  size_mean hc hw (Ev.all bag_ae) hy

/-- The spray satisfies the same bound as the family of translates. -/
lemma size_spray (u : Seed) (b : Window) (h : ℋ ℝ)
    (hf : Ev (Smooth f)) (hw : Ev (Continuous w))
    (hg : ∀ y : ℋ Pt, Ev (y ∈ bag) → Size K (fun x => f (x - h • send b y)) w) :
    Size K (spray b h u f) w := by
  refine size_bag (f := fun y x => u y • f (x - h • send b y)) ?_ hw ?_
  · evt [hf]
    exact (Smooth.contDiff (by intro; unfold Function.uncurry; est)).continuous
  intro y hy
  filter_upwards [hg y hy] with z hz
  est
  weigh

variable [CompleteSpace E]

/-- First-order accuracy: the error pays the scale times a bound on
translated gradients, as for `size_diff`. -/
lemma size_wash_error (b : Window) (h : ℋ ℝ) (hf : Ev (Smooth f)) (hw : Ev (Continuous w))
    (hg : ∀ z : ℋ Pt, K.g.Dom z h → Size K (fun x => grad4 f (x-z)) w) :
    Size K (f - spray b h kernel f) (fun x => h * w x) := by
  have e : Ev ((fun x => ∫ y, kernel y • (f x - f (x - h • send b y)) ∂bagMeasure)
      = f - spray b h kernel f) := by
    evt [hf]
    exact funext fun x => (wash_difference _ _ hf x).symm
  refine (size_bag (f := fun y x => kernel y • (f x - f (x - h • send b y)))
    ?_ (w := fun x => h * w x) (hw.mono fun h => continuous_const.mul h) ?_).congr e
  · evt [hf]
    exact (Smooth.contDiff (by intro; unfold Function.uncurry; est)).continuous
  intro y hy
  filter_upwards [size_diff hf (dom_send hy b h) hw hg] with z hz
  est
  weigh

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
