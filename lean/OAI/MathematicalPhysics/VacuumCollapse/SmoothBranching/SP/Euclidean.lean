module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP.Fresnel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Stationary phase: Fourier synthesis and zooming at a critical point

## Fourier synthesis of compact factors

Input estimates for the growing-dimensional Wick bound. A fixed-dimensional
compactly supported amplitude has a Fourier representation with two moments
estimated separately: the mass uses only low derivatives; the high moment uses
more derivatives and a larger constant, depending also on the moment order.

## Center zoom

Use the usual stationary phase rescaling `x = t y`, `t = K⁻¹ᐟ²`, reducing
the normalized integral (`osci`) to a rescaled one. To obtain an error
uniform in difference cubes, we vary t down to zero *with a fixed extra
cutoff* `m(y)` and later bound the t-derivative via nonstationary phase
(elsewhere in the formalization).

Here:
* `Zoom.hasDerivAt` for t > 0, using the Euler derivative and the rescaled
  amplitude `drive` (in subsequent estimates, the t-denominators cancel
  against powers of `‖t • y‖`).
* `Zoom.tendsto` as t ↓ 0; a quadratic phase with cutoff amplitude remains.
* `Zoom.tendstoQuad`: as the cutoff tends to 1 through dilates of a fixed
  bump, the quadratic integral tends to the Fresnel term, by Fourier inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open scoped FastInstances FastInstances.Normed
open MeasureTheory Metric Micro

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a : (ι → ℝ) → E}

local notation "d" => Fintype.card ι
local notation "T" => ((2 * Real.pi)^d)⁻¹

/-- A positive comparison constant. -/
def cost (ι : Type) [Fintype ι] (k : ℕ) : ℝ :=
  let n := Fintype.card ι
  1 + ((2^k * (1 + n : ℝ)^(n+1+k) * 2^n) *
    ∫ x : ι → ℝ, (brk x ^ (n+1))⁻¹)

theorem one_le_cost (ι : Type) [Fintype ι] (k : ℕ) : 1 ≤ cost ι k := by
  unfold cost
  dsimp only
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity)
    (integral_nonneg fun x => inv_nonneg.mpr (pow_nonneg (brk_pos _).le _))

private theorem billFT {x : ι → ℝ} {B : ℝ} (k : ℕ)
    (hc : ContDiff ℝ (↑(d + 1 + k : ℕ)) a)
    (hs : tsupport a ⊆ closedBall x 1)
    (hb : ∀ l : List ι, l.length ≤ d + 1 + k → ∀ y, ‖pds l a y‖ ≤ B) :
    Bill volume (fun ξ => (1 + ‖ξ‖)^k * ‖T • ft a ξ‖) (cost ι k * B) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb [] (Nat.zero_le _) 0)
  let C := 2^k * (1 + d : ℝ)^(d+1+k) * 2^d
  have h : Bill volume (fun ξ : ι → ℝ => (brk ξ ^ (d+1))⁻¹)
      (∫ ξ : ι → ℝ, (brk ξ ^ (d+1))⁻¹) :=
    ⟨fun ξ => inv_nonneg.mpr (pow_nonneg (brk_pos _).le _),
      integrable_brk_inv_pow (Nat.lt_succ_self _), le_rfl⟩
  refine Bill.mono ((h.scale (show 0 ≤ C * B by unfold C; positivity)).of_le ?_ ?_ ?_) ?_
  · have hs' : HasCompactSupport a :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
    have hF := continuous_ft (hc.continuous.integrable_of_hasCompactSupport hs')
    exact (((continuous_const.add continuous_norm).pow _).mul
      (continuous_const.smul hF).norm).aestronglyMeasurable
  · intro ξ; positivity
  · intro ξ
    have ha := norm_ft_decay (r := 1) (B := B) one_pos zero_le_one hc hs
      (by simpa using hb) ξ
    rw [one_smul, mul_one] at ha
    have hnorm : ‖T • ft a ξ‖ ≤ ‖ft a ξ‖ := by
      simpa only [ift_eq_ft, neg_neg] using norm_ift_le_ft a (-ξ)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (brk_pos _) _)]
    have hx : 1 + ‖ξ‖ ≤ 2 * brk ξ :=
      (two_mul (brk ξ)).symm ▸ add_le_add (one_le_brk _) (norm_le_brk _)
    calc
      _ ≤ (2 * brk ξ)^k * ‖ft a ξ‖ * brk ξ ^ (d+1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) hnorm (norm_nonneg _)
            (pow_nonneg (mul_nonneg (by positivity) (brk_pos _).le) _))
          (pow_nonneg (brk_pos _).le _)
      _ = 2^k * (‖ft a ξ‖ * brk ξ ^ (d+1+k)) := by rw [pow_add _ (d+1), mul_pow]; rarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by unfold C; rarith)
  · change C * B * _ ≤ (1 + C * _) * B
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB

theorem rep_compact [CompleteSpace E] {x : ι → ℝ} {B Bh : ℝ} (k : ℕ)
    (hc : ContDiff ℝ (↑(d + 1 + k : ℕ)) a)
    (hs : tsupport a ⊆ closedBall x 1)
    (hB : 1 ≤ B)
    (low : ∀ l : List ι, l.length ≤ d + 1 → ∀ y, ‖pds l a y‖ ≤ B)
    (high : ∀ l : List ι, l.length ≤ d + 1 + k → ∀ y, ‖pds l a y‖ ≤ Bh) :
    Rep k 1 (cost ι 0 * B) (cost ι k * Bh) a := by
  have hs' : HasCompactSupport a :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have hF := continuous_ft (hc.continuous.integrable_of_hasCompactSupport hs')
  refine ⟨one_pos, ι → ℝ, inferInstance, volume, id, fun ξ => T • ft a ξ, inferInstance,
    measurable_id, (continuous_const.smul hF).aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro y
    have h := congrFun (ift_ft_of_compact hc hs' (by omega)) y
    simp_rw [id_eq, smul_comm _ T, integral_smul]
    exact h.symm
  · have m : d + 1 + 0 ≤ d + 1 + k := by omega
    simpa only [pow_zero, one_mul] using billFT 0 (hc.of_le (by exact_mod_cast m)) hs low
  · simp only [div_one, id_eq]
    exact (billFT k hc hs high).mono (le_mul_of_one_le_left
      (billFT k hc hs high).bound_nonneg (one_le_mul_of_one_le_of_one_le (one_le_cost ..) hB))

/-! ## Center zoom -/

open Complex Filter Topology Set

local notation "V₀" => (ι → ℝ)

variable {φ : (ι → ℝ) → ℝ}

/-- Normalized oscillatory integral in our convention. -/
def osci (K : ℝ) (φ : V₀ → ℝ) (a : V₀ → E) : E :=
  weight ι K • ∫ x, cis (K * φ x) • a x

structure Center (φ : V₀ → ℝ) (H : Matrix ι ι ℝ) : Prop where
  val : φ 0 = 0
  grad (i : ι) : pd i φ 0 = 0
  hessian (i j : ι) : pd j (pd i φ) 0 = H i j

namespace Zoom
open SmoothBranching.Extensions

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : (ι → ℝ) → F} {t : ℝ} {m : (ι → ℝ) → ℂ} {H : Matrix ι ι ℝ}

def phase (t : ℝ) (φ : V₀ → ℝ) (y : V₀) : ℝ := φ (t • y) / t^2

def rad (f : V₀ → F) (x : V₀) : F :=
  ∑ i, x i • pd i f x

def defect (φ : V₀ → ℝ) (x : V₀) : ℝ := rad φ x - 2 * φ x

def drive (t : ℝ) (φ : V₀ → ℝ) (a : V₀ → E) (y : V₀) : E :=
  t⁻¹ • rad a (t • y) + (defect φ (t • y) / t^3) • (I • a (t • y))

def J (m : V₀ → ℂ) (φ : V₀ → ℝ) (a : V₀ → E) (t : ℝ) : E :=
  weight ι 1 • ∫ y, cis (phase t φ y) • m y • a (t • y)

private theorem lineDer {y : V₀} (hf : DifferentiableAt ℝ f (t • y)) :
    HasDerivAt (fun s : ℝ => f (s • y)) (∑ i, y i • pd i f (t • y)) t := by
  rw [← fderiv_apply_eq_sum_pd]
  have e : HasDerivAt (fun s : ℝ => s • y) y t := by
    simpa using (hasDerivAt_id' t).smul_const y
  exact hf.hasFDerivAt.comp_hasDerivAt _ e

private theorem radDer (ht : 0 < t) {y : V₀} (hf : DifferentiableAt ℝ f (t • y)) :
    HasDerivAt (fun s : ℝ => f (s • y)) (t⁻¹ • rad f (t • y)) t := by
  unfold rad
  rw [← fderiv_apply_eq_sum_pd, map_smul, inv_smul_smul₀ ht.ne',
    fderiv_apply_eq_sum_pd]
  exact lineDer hf

theorem tendsto_phase (hc : ContDiffAt ℝ 2 φ 0) (h : Center φ H) (y : V₀) :
    Tendsto (fun t => phase t φ y) (𝓝[>] 0) (𝓝 (quad H y)) := by
  let g (t : ℝ) := ∑ i, y i • pd i φ (t • y)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.smul (tendsto_const_nhds (x := y))
  have dg : HasDerivAt g (y ⬝ᵥ H.mulVec y) 0 := by
    show HasDerivAt g (∑ i, y i * (∑ j, H i j * y j)) 0
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hd := (hc.pd i (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have e := (lineDer (f := pd i φ) (t := 0) (y := y) (by simpa using hd)).const_mul (y i)
    simpa only [zero_smul, h.hessian, smul_eq_mul, mul_comm (H i _)] using e
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := g) (g' := fun t => 2 * t) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hz.eventually (hc.eventually (by decide))] with t ht
    exact lineDer (ht.differentiableAt (by decide))
  · exact .of_forall fun t => by simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using by positivity
  · simpa only [h.val] using! hc.continuousAt.tendsto.comp hz
  · simpa using ht.pow 2
  · have hg0 : g 0 = 0 := by simp [g, h.grad]
    refine ((dg.tendsto_slope.div_const 2).mono_left (nhdsGT_le_nhdsNE _)).congr ?_
    intro t
    simp [slope_def_field, hg0, ← div_mul_eq_div_div, mul_comm]

theorem drive_zero {y : V₀} (hy : t • y ∉ tsupport a) : drive t φ a y = 0 := by
  have hda : fderiv ℝ a (t • y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun e => hy (tsupport_fderiv_subset ℝ e))
  rw [drive, image_eq_zero_of_notMem_tsupport hy, rad, ← fderiv_apply_eq_sum_pd, hda]
  simp

private theorem radCont {x} (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (rad f) x := by
  have hp (i) := (hf.pd i (m := 0) (by simp)).continuousAt
  unfold rad
  exact tendsto_finsetSum _ (fun i _ => (continuous_apply i).continuousAt.smul (hp i))

private theorem driveCont (ha : ContDiff ℝ 1 a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 φ x)
    (t) (ht : 0 < t) (y) :
    ContinuousAt (fun p : ℝ × V₀ => drive p.1 φ a p.2) (t, y) := by
  let r (p : ℝ × V₀) := p.1 • p.2
  have g : ContinuousAt r (t, y) := by unfold r; fun_prop
  by_cases h : t • y ∈ tsupport a
  · have cd : ContinuousAt (defect φ) (t • y) :=
      (radCont (hp _ h)).sub (continuousAt_const.mul (hp _ h).continuousAt)
    have tcont : ContinuousAt Prod.fst (t, y) := continuousAt_fst
    have ca := (radCont ha.contDiffAt).comp (f := r) g
    have cb := (cd.comp (f := r) g).div (tcont.pow 3) (pow_ne_zero _ ht.ne')
    have cv := (continuousAt_const (y := I)).smul (ha.continuous.continuousAt.comp (f := r) g)
    exact without_expected_type ((tcont.inv₀ ht.ne').smul ca).add (cb.smul cv)
  · refine continuousAt_const (y := (0 : E)) |>.congr ?_
    filter_upwards [g.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with p hp
    exact (drive_zero hp).symm

omit [DecidableEq ι] in
private theorem productCont (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 φ x)
    {b : V₀ → E} (hb : Continuous b) (hz : ∀ y, t • y ∉ tsupport a → b y = 0)
    (hm : Continuous m) :
    Continuous (fun y => cis (phase t φ y) • m y • b y) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have g : ContinuousAt (fun z => t • z) y := by fun_prop
  by_cases h : t • y ∈ tsupport a
  · have c : ContinuousAt (phase t φ) y :=
      ((hp _ h).continuousAt.comp g).div_const _
    exact (continuous_cis.continuousAt.comp c).smul (hm.continuousAt.smul hb.continuousAt)
  · refine continuousAt_const (y := (0 : E)) |>.congr ?_
    filter_upwards [g.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h)] with z hz'
    simp [hz z hz']

private theorem productDer (ha : ContDiff ℝ 1 a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 φ x)
    (z : ℂ) (ht : 0 < t) (y) :
    HasDerivAt (fun s => cis (phase s φ y) • z • a (s • y))
      (cis (phase t φ y) • z • drive t φ a y) t := by
  by_cases h : t • y ∈ tsupport a
  · have dp : HasDerivAt (fun s => phase s φ y) (defect φ (t • y) / t^3) t := by
      have dφ := (hp _ h).differentiableAt one_ne_zero
      convert! (radDer ht dφ).div (hasDerivAt_pow 2 t) (by positivity) using 1
      unfold defect
      norm_num [smul_eq_mul]
      field_simp
    have dc := (((ofRealCLM.hasFDerivAt.comp_hasDerivAt _ dp).const_mul I).cexp)
    have da := radDer ht (ha.differentiable one_ne_zero (t • y))
    convert! dc.smul (da.const_smul z) using 1
    simp only [cis, drive, smul_add, Function.comp_apply, ofRealCLM_apply, Pi.smul_apply]
    rw [mul_smul (exp _), mul_smul I, Complex.coe_smul]
    rw [smul_comm _ (I : ℂ), smul_comm z I, smul_comm z (_ / _)]
  · rw [drive_zero h, smul_zero, smul_zero]
    apply (hasDerivAt_const _ (0 : E)).congr_of_eventuallyEq
    have g : ContinuousAt (fun s : ℝ => s • y) t := by fun_prop
    filter_upwards [g.eventually (notMem_tsupport_iff_eventuallyEq.mp h)] with s hs
    rw [hs]
    simp

theorem hasDerivAt (ha : ContDiff ℝ 1 a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 φ x)
    (hm : Continuous m) (hs : HasCompactSupport m) (ht : 0 < t) :
    HasDerivAt (J m φ a)
      (weight ι 1 • ∫ y, cis (phase t φ y) • m y • drive t φ a y) t := by
  obtain ⟨s, hc, hn, hs'⟩ := exists_compact_subset isOpen_Ioi (show t ∈ Ioi 0 from ht)
  rw [mem_interior_iff_mem_nhds] at hn
  obtain ⟨B, hB⟩ := (hc.prod hs).exists_bound_of_continuousOn
    (f := fun p => drive p.1 φ a p.2)
    (fun p h => (driveCont ha hp p.1 (hs' h.1) p.2).continuousWithinAt)
  have h (u : ℝ) : Integrable (fun y => cis (phase u φ y) • m y • a (u • y)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact productCont hp (ha.continuous.comp (show Continuous (fun y : V₀ => u • y) by fun_prop))
        (fun _ => image_eq_zero_of_notMem_tsupport) hm
    · exact hs.smul_right.smul_left
  have c : Continuous (drive t φ a) := continuous_iff_continuousAt.mpr fun y =>
    (driveCont ha hp t ht y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (.of_forall fun u => (h u).1) (h t)
    (F' := fun u y => cis (phase u φ y) • m y • drive u φ a y)
    (productCont hp c (fun _ => drive_zero) hm).aestronglyMeasurable ?_
    ((hm.integrable_of_hasCompactSupport hs).norm.mul_const B)
    (.of_forall fun y u hu => productDer ha hp _ (hs' hu) y)).2.const_smul _
  refine .of_forall fun y u hu => ?_
  rw [norm_smul, norm_smul, norm_cis, one_mul]
  by_cases hy : y ∈ tsupport m
  · exact mul_le_mul_of_nonneg_left (hB (u, y) ⟨hu, hy⟩) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul, zero_mul]

def quadratic (m : V₀ → ℂ) (H : Matrix ι ι ℝ) (v : E) : E :=
  weight ι 1 • ∫ y, cis (quad H y) • m y • v

theorem tendsto (ha : Continuous a) (hsa : HasCompactSupport a)
    (hp : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 φ x)
    (hm : Continuous m) (hs : HasCompactSupport m)
    (hc : ContDiffAt ℝ 2 φ 0) (h : Center φ H) :
    Tendsto (J m φ a) (𝓝[>] 0) (𝓝 (quadratic m H (a 0))) := by
  obtain ⟨B, hB⟩ := hsa.exists_bound_of_continuous ha
  unfold J quadratic
  apply tendsto_const_nhds.smul
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖m y‖ * B)
    (.of_forall fun t => ?_) (.of_forall fun t => .of_forall fun y => ?_)
    ((hm.integrable_of_hasCompactSupport hs).norm.mul_const _) (.of_forall fun y => ?_)
  · have ca : Continuous (fun y => a (t • y)) := by fun_prop
    exact (productCont hp ca (fun _ => image_eq_zero_of_notMem_tsupport) hm).aestronglyMeasurable
  · rw [norm_smul, norm_smul, norm_cis, one_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · have ca : Continuous (fun t : ℝ => a (t • y)) := by fun_prop
    have ta := ca.continuousAt.continuousWithinAt (x := 0) (s := Ioi 0)
    rw [ContinuousWithinAt, zero_smul] at ta
    exact (continuous_cis.continuousAt.tendsto.comp (tendsto_phase hc h y)).smul
      (tendsto_const_nhds.smul ta)

theorem tendstoQuad [CompleteSpace E] (g : Good H)
    (hm : ContDiff ℝ (↑(d+1 : ℕ)) m) (hs : HasCompactSupport m) (h0 : m 0 = 1) (v : E) :
    Tendsto (fun r : ℝ => quadratic (fun y => m (r • y)) H v)
      (𝓝[>] 0) (𝓝 (fre H • v)) := by
  let b ξ := T • ft m ξ • v
  have hb : Integrable b :=
    ((integrable_ft hm hs (Nat.lt_succ_self _)).smul_const v).smul T
  have rep (x) : m x • v = ∫ ξ, cis (ξ ⬝ᵥ x) • b ξ := by
    simp only [b, smul_comm _ T, smul_smul (cis _), integral_smul, integral_smul_const]
    rw [← smul_assoc]
    exact congrArg (· • v) (congrFun (ift_ft_of_compact hm hs (Nat.lt_succ_self _)) x).symm
  have z : v = ∫ ξ, b ξ := by simpa [h0, cis] using rep 0
  let c r ξ := cis (-quad H⁻¹ ((r : ℝ) • ξ))
  have lim : Tendsto (fun r => ∫ ξ, c r ξ • b ξ) (𝓝[>] 0) (𝓝 v) := by
    rw [z]
    have dq : Continuous (quad H⁻¹) := by
      unfold quad Matrix.mulVec dotProduct
      fun_prop
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖b ξ‖)
      (.of_forall fun r => ?_) (.of_forall fun r => .of_forall fun ξ => ?_) hb.norm
      (.of_forall fun ξ => ?_)
    · have cc : Continuous (c r) :=
        continuous_cis.comp (dq.comp (by fun_prop)).neg
      exact cc.aestronglyMeasurable.smul hb.1
    · simp [norm_smul, c, norm_cis]
    · have cc : Continuous (fun r => c r ξ) :=
        continuous_cis.comp (dq.comp (by fun_prop)).neg
      have h := (cc.tendsto 0).smul (tendsto_const_nhds (x := b ξ))
      simpa [c, quad, cis] using h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine (tendsto_const_nhds.smul lim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hmr : Integrable (fun y => m (r • y)) :=
    (hm.continuous.integrable_of_hasCompactSupport hs).comp_smul hr.ne'
  have hξ : Continuous (fun ξ : V₀ => r • ξ) := by fun_prop
  have eq := fresnel g one_pos (hmr.smul_const v) hξ.measurable hb fun x => by
    simpa only [smul_dotProduct, dotProduct_smul] using rep (r • x)
  simpa only [one_mul, div_one] using! eq.symm

omit [DecidableEq ι] in
theorem osci_eq {K : ℝ} (ht : 0 < t) (hk : K = (t^2)⁻¹)
    (hm : ∀ y, t • y ∈ tsupport a → m y = 1) :
    osci K φ a = J m φ a t := by
  subst K
  let f x := cis ((t^2)⁻¹ * φ x) • a x
  have h : J m φ a t = weight ι 1 • ∫ y, f (t • y) := by
    unfold J f phase
    congr 2
    funext y
    by_cases hy : t • y ∈ tsupport a
    · rw [hm _ hy, one_smul, div_eq_mul_inv, mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [h, Measure.integral_comp_smul, Module.finrank_fintype_fun_eq_card,
    abs_of_pos (by positivity), smul_smul]
  have hw : weight ι ((t^2)⁻¹) = weight ι 1 * (t^d)⁻¹ := by
    unfold weight
    rw [show (t^2)⁻¹ / (2 * Real.pi) = (1 / (2 * Real.pi)) * (t^2)⁻¹ by
          rw [one_div, div_eq_mul_inv, mul_comm ((t^2)⁻¹)],
      Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq ht.le, mul_pow, inv_pow]
  rw [osci, hw]

/-! ### Cubic cancellation -/

private theorem pdEuler {x} (F : ι → V₀ → ℝ)
    (hd : ∀ j, DifferentiableAt ℝ (F j) x) (hc : DifferentiableAt ℝ φ x)
    (i : ι) :
    pd i (fun y => (∑ j, y j * F j y) - φ y) x =
      F i x + (∑ j, x j * pd i (F j) x) - pd i φ x := by
  have hj (j) : DifferentiableAt ℝ (fun y : V₀ => y j) x := by fun_prop
  have hb (j) := (hj j).mul (hd j)
  have ds : DifferentiableAt ℝ (fun y => ∑ j, y j * F j y) x := by fun_prop
  rw [pd_fun_sub ds hc, pd_fun_sum]
  · simp only [pd_fun_mul (hj _) (hd _), pd_proj, Finset.sum_add_distrib]
    simp
  · exact fun j _ => hb j

private theorem pd_defect {x} (hc : ContDiffAt ℝ 2 φ x) (i : ι) :
    pd i (defect φ) x = (∑ j, x j * pd i (pd j φ) x) - pd i φ x := by
  have hd (j) := (hc.pd j (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc' : DifferentiableAt ℝ (fun y => 2 * φ y) x :=
    differentiableAt_const _ |>.mul (hc.differentiableAt (by decide))
  change pd i (fun y => (∑ j, y j * pd j φ y) - 2 * φ y) x = _
  rw [pdEuler _ hd hc' i, show pd i (fun y => 2 * φ y) x = 2 * pd i φ x
    from pd_fun_const_smul (2:ℝ)]
  rarith

theorem defect_vanish (hc : ContDiffAt ℝ 3 φ 0)
    (h : Center φ H) (hs : H.IsSymm) (l : List ι) (hl : l.length ≤ 2) :
    pds l (defect φ) 0 = 0 := by
  have hc' : ContDiffAt ℝ 2 φ 0 := hc.of_le (by decide)
  match l with
  | [] => simp [defect, rad, h.val]
  | [i] => simp [pds_cons, pd_defect hc', h.grad]
  | [j, i] =>
    have eq := (hc'.eventually (by decide)).mono (fun _ hx => pd_defect hx i)
    change EventuallyEq _ (pd i (defect φ)) (fun x => _ - pd i φ x) at eq
    have hi (k) := hc.pd k (m := 2) (by norm_num)
    have hi' (k) := ((hi k).pd i (m := 1) (by norm_num)).differentiableAt one_ne_zero
    change pd j (pd i (defect φ)) 0 = 0
    rw [eq.pd_eq, pdEuler _ hi' ((hi i).differentiableAt (by decide)) j]
    simp [h.hessian, hs.apply i j]
  | _ :: _ :: _ :: _ => simp at hl

end Zoom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SP
