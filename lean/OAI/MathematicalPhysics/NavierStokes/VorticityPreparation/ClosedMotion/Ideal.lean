module

public import OAI.Analysis.HeatKernel.Action
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.TwoScaleExpansion
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SynthMotion

/-!
# Oscillatory displacement as a particle motion; damping lemma

## The ideal motion

The flow of the frozen field is smooth jointly in the phase and position.
Substituting the fast phases preserves trajectories because they are
constant along the flow. The many local motions all happen simultaneously
on disjoint patches, as in Paper I §2.

`ideal` is this motion over unit time, to be approximated by one path of
actual controls and eventually compressed in time. We give global rate
estimates and local identities for its derivative.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.ClosedMotion
open KernelOperators (heat_eq)

open Set Filter Metric _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology Real ENNReal FastVector

namespace Stencil
variable {e : Fin 3} {S : Set R3} (d : Stencil e S)

private lemma vc (z) : CompleteVelocity ∞ (fun _ => d.frozen z) univ := by
  refine CompleteVelocity.of_support (by simp) le_rfl ordConnected_univ (cxOn_of_contDiff
    (d.frozen_smooth.comp (contDiff_const.prodMk contDiff_snd))) d.compact ?_
  exact fun _ _ => Function.support_subset_iff'.mp (d.frozen_supp z)

private lemma smooth_pos :
    ContDiff ℝ ∞ (fun p : Variables => flow (fun _ => d.frozen p.2.1) 0 p.1 p.2.2) := by
  -- Add the frozen phase as an extra dynamical coordinate.
  let v (_ : ℝ) (p : Phase × R3) := ((0 : Phase), d.frozen p.1 p.2)
  have hc : ContDiff ℝ ∞ (Function.uncurry v) :=
    contDiff_const.prodMk (d.frozen_smooth.comp contDiff_snd)
  have sol (s z x) : IsIntegralCurveOn
      (fun t => (z, flow (fun _ => d.frozen z) s t x)) v univ :=
    fun t ht => (hasDerivWithinAt_const t _ z).prodMk
      ((d.vc z).flow_deriv (mem_univ s) ht x)
  have hv : CompleteVelocity ∞ v univ := CompleteVelocity.of_exists (by simp) le_rfl ordConnected_univ
    (cxOn_of_contDiff hc) fun s _ p => ⟨_, sol s p.1 p.2, by simp⟩
  have joint := (hv.flow_joint_univ hc).snd.comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  convert joint using 1
  funext p
  exact (congrArg Prod.snd (hv.flow_eq' (mem_univ _) (mem_univ p.1)
    (sol 0 p.2.1 p.2.2) (x := p.2) (by simp))).symm

/-- The frozen flow used in `Expansion`. -/
@[no_expose] def front : Front d where
  pos p := flow (fun _ => d.frozen p.2.1) 0 p.1 p.2.2
  smooth := d.smooth_pos
  init := by simp
  velocity z x := by
    simpa using ((d.vc z).flow_deriv (mem_univ 0) (mem_univ 0) x).hasDerivAt univ_mem
  fixed _ z _ hx := (d.vc z).flow_fixed (mem_univ _) (mem_univ _)
    fun _ _ => Function.support_subset_iff'.mp (d.frozen_supp z) _ hx

lemma travel_frozen (s k x) :
    HasDerivAt (fun r => d.front.travel r k x)
      (d.frozen (mode e k x) (d.front.travel s k x)) s :=
  ((d.vc (mode e k x)).flow_deriv (mem_univ 0) (mem_univ s) x).hasDerivAt univ_mem

lemma travel_height (s k x) : d.front.travel s k x e = x e := by
  have h (r) : HasDerivAt (fun t => d.front.travel t k x e) 0 r := by
    exact ((EuclideanSpace.proj e).hasFDerivAt.comp_hasDerivAt
      r (d.travel_frozen r k x)).congr_deriv (d.frozen_h ..)
  refine (is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt)
    (fun r => (h r).deriv) s 0).trans ?_
  simp [Front.travel, osc, d.front.init]

lemma travel_sol (s k x) :
    HasDerivAt (fun r => d.front.travel r k x) (d.wave k (d.front.travel s k x)) s := by
  simp only [wave, mode, d.travel_height]
  exact d.travel_frozen ..

lemma travel_avoids (s k) {K : Set R3} (hK : Disjoint S K) {x} (hx : x ∉ K) :
    d.front.travel s k x ∉ K := by
  intro hy
  have hy' := d.front.fixed s (mode e k x) _ (Set.disjoint_right.mp hK hy)
  have he := ((d.vc (mode e k x)).bijective (mem_univ 0) (mem_univ s)).1
    (a₂ := x) hy'
  exact hx (he ▸ hy)

end Stencil

namespace Mesh
variable {K : Set R3} (m : Mesh K)

def total := ⋃ i, m.patch i

def others (i : m.Index) := ⋃ j : {j // j ≠ i}, m.patch j

lemma total_compact : IsCompact m.total :=
  isCompact_iUnion fun i => (m.stencil i).compact

lemma others_cl (i) : IsClosed (m.others i) :=
  isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall

lemma apart (i) : Disjoint (m.patch i) (m.others i) :=
  disjoint_iUnion_right.mpr fun j => m.disjoint_patch j.2.symm

variable (h : Scale)

/-- Generator to track for one unit of time; the negative sign means
the *inverse* particle motion (for one-form pullback) follows the frozen
field for positive time. -/
def driver (x : R3) := (-h.step) • ∑ i, (m.stencil i).wave h.freq x

lemma driver_smooth : ContDiff ℝ ∞ (m.driver h) :=
  contDiff_const.fun_smul (ContDiff.sum fun i _ => (m.stencil i).wave_smooth _)

lemma driver_div : coordDivergence (m.driver h) = 0 := by
  funext x
  unfold driver
  rw [coordDivergence_op.const_smul, coordDivergence_op.sum]
  · simp [Stencil.wave_div]
  · exact fun i _ => ((m.stencil i).wave_smooth _).differentiable (by simp) x

lemma driver_zero (x) (hx : x ∉ m.total) : m.driver h x = 0 := by
  rw [driver, Finset.sum_eq_zero, smul_zero]
  exact fun i _ => by_contra fun hn => hx (mem_iUnion.mpr ⟨i, (m.stencil i).wave_supp _ hn⟩)

lemma driver_eq (i) {x} (hx : x ∉ m.others i) :
    m.driver h x = (-h.step) • (m.stencil i).wave h.freq x := by
  rw [driver, Finset.sum_eq_single i]
  · exact fun j _ hj => by_contra fun hn => hx (mem_iUnion.mpr
      ⟨⟨j, hj⟩, (m.stencil j).wave_supp _ hn⟩)
  · simp

private lemma regular : PotentialSynthesis.Scene.Regular m.total (m.driver h) :=
  ⟨m.total_compact, m.driver_smooth h, m.driver_div h, m.driver_zero h⟩

@[no_expose] def ideal : Motion := (m.regular h).motion.choose

lemma ideal_auto : PotentialSynthesis.Scene.Auto m.total (m.driver h) (m.ideal h) :=
  (m.regular h).motion.choose_spec

lemma ideal_eq (t) : m.ideal h t = flow (fun _ => m.driver h) 0 t :=
  (m.ideal_auto h).act t

lemma ideal_local (i) (t : ℝ) {x} (hx : x ∉ m.others i) :
    m.ideal h t x = (m.stencil i).front.travel (-h.step * t) h.freq x := by
  rw [m.ideal_eq]
  refine (m.ideal_auto h).vc.flow_eq' (mem_univ _) (mem_univ t)
    (γ := fun t => (m.stencil i).front.travel (-h.step * t) h.freq x) ?_
    (by simp [Front.travel, osc, Front.init])
  intro r _
  beta_reduce
  rw [m.driver_eq h i ((m.stencil i).travel_avoids _ _ (m.apart i) hx)]
  have hd : HasDerivAt (fun r => -h.step * r) (-h.step) r := by
    simpa using (hasDerivAt_id' r).const_mul (-h.step)
  exact (((m.stencil i).travel_sol _ _ _).scomp r hd).hasDerivWithinAt

lemma ideal_df (i t) {x} (hx : x ∉ m.others i) :
    fderiv ℝ (m.ideal h t) x =
      fderiv ℝ ((m.stencil i).front.travel (-h.step * t) h.freq) x := by
  apply EventuallyEq.fderiv_eq
  filter_upwards [(m.others_cl i).isOpen_compl.mem_nhds hx] with y hy
  exact m.ideal_local h i t hy

lemma ideal_others (i t) {x} (hx : x ∈ m.others i) :
    m.ideal h t x ∈ m.others i := by
  by_contra hy
  rw [← (m.ideal h).symm_apply_apply t x, (m.ideal_auto h).symm, m.ideal_local h i _ hy] at hx
  exact (m.stencil i).travel_avoids _ _ (m.apart i) hy hx

lemma ideal_vertical (i t) {x} (hx : x ∉ m.others i) :
    transp (fderiv ℝ (m.ideal h t) x) (unitVec i.2) = unitVec i.2 := by
  rw [m.ideal_df h i t hx]
  let τ := (m.stencil i).front.travel (-h.step * t) h.freq
  let proj := EuclideanSpace.proj (𝕜 := ℝ) i.2
  have he : proj ∘ τ = proj := funext fun y => (m.stencil i).travel_height ..
  have hd := proj.hasFDerivAt.comp x (f := τ)
    (((m.stencil i).front.travel_sm _ _).differentiable (by simp) x).hasFDerivAt
  rw [he] at hd
  refine ext_inner_left ℝ fun v => ?_
  rw [inner_transp]
  simp only [← dot_eq_inner, dot_unitVec_right]
  exact DFunLike.congr_fun (hd.unique proj.hasFDerivAt) v

lemma ideal_profile (i : m.Index) (t s) (hs : s = -h.step * t) (hd : |s| = h.step) (x) :
    h.val • (transp (fderiv ℝ (m.ideal h t) x) ((m.stencil i).a (m.ideal h t x)) -
       grad ((m.stencil i).front.gauge s h.freq) x) =
      (m.stencil i).front.profile h s x := by
  subst s
  rw [← Front.profile_eq _ _ _ hd]
  by_cases hx : x ∈ m.others i
  · have hn {x} (hx : x ∈ m.others i) := Set.disjoint_right.mp (m.apart i) hx
    have hz {x} (hx : x ∈ m.others i) : (m.stencil i).a x = 0 :=
      Function.support_subset_iff'.mp (m.stencil i).a_supp _ (hn hx)
    rw [hz (m.ideal_others h i t hx), Front.travel, osc, Front.fixed _ _ _ _ (hn hx),
      hz hx, map_zero, map_zero]
  · rw [m.ideal_local h i t hx, m.ideal_df h i t hx]

end Mesh

namespace Mesh
variable {K : Set R3} (m : Mesh K)
variable {ι : Type} {h : ι → Scale} {t : ι → ℝ}

private def regions : Option m.Index → Set R3
  | none => m.totalᶜ
  | some i => m.patch i

private lemma cover_regions (x : R3) : ∃ i, x ∈ m.regions i := by
  by_cases hx : x ∈ m.total
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨some i, hi⟩
  · exact ⟨none, hx⟩

private lemma duration (h : Scale) {t : ℝ} (ht : |t| ≤ 1) : |-h.step * t| ≤ h.step := by
  rw [abs_mul, abs_neg, abs_of_pos h.step_pos]
  exact mul_le_of_le_one_right h.step_pos.le ht

lemma ideal_rate (ht : ∀ i, |t i| ≤ 1) (x : ι → R3) :
    Rate h 8 (fun i => m.ideal (h i) (t i) (x i) - x i) := by
  apply Rate.cover (fun p i => x i ∈ m.regions p) (fun i => m.cover_regions _)
  rintro (_ | p)
  · exact Rate.zero.congr fun i => sub_eq_zero.mpr ((m.ideal_auto _).support _ _ i.prop)
  · refine ((m.stencil p).front.travel_rate
      (fun i => duration _ (ht i.val)) (fun i => x i.val)).congr fun i => ?_
    rw [m.ideal_local _ p _ (Set.disjoint_left.mp (m.apart p) i.prop)]

lemma ideal_deriv_rate (ht : ∀ i, |t i| ≤ 1) (x : ι → R3) :
    Rate h (-9) (fun i => fderiv ℝ (m.ideal (h i) (t i)) (x i)) := by
  apply Rate.cover (fun p i => x i ∈ m.regions p) (fun i => m.cover_regions _)
  rintro (_ | p)
  · refine ((Rate.const _ (ContinuousLinearMap.id ℝ R3)).mono (by decide)).congr fun i => ?_
    have he : m.ideal (h i) (t i) =ᶠ[𝓝 (x i)] id := by
      filter_upwards [m.total_compact.isClosed.isOpen_compl.mem_nhds i.prop] with y hy
      exact (m.ideal_auto _).support _ _ hy
    rw [he.fderiv_eq, fderiv_id]
  · refine ((m.stencil p).front.travel_deriv_rate
      (fun i => duration _ (ht i.val)) (x := fun i => x i.val) (fun i => i.prop)).congr ?_
    exact fun i => m.ideal_df _ p _ (Set.disjoint_left.mp (m.apart p) i.prop)

end Mesh

/-!
## Damping at the pause: pointwise calculation

For the loop of the simultaneous preparation theorem (Paper I),
backtransport of the first gain through the diffusion interval. We work
*before* projection; the resulting estimates do not need localization
bounds on Leray kernels.
-/

variable {ι : Type} {h : ι → Scale} {t : ι → ℝ}

/-- Pause diffusion lengths comparable to h^16. -/
structure Diffusion (h : ι → Scale) (t : ι → ℝ) : Prop where
  pos : ∀ i, 0 < t i
  length : Rate h 16 (fun i => √(t i))
  inv : Rate h (-16) (fun i => (√(t i))⁻¹)

lemma Diffusion.comp {κ : Type} (ht : Diffusion h t) (k : κ → ι) :
    Diffusion (fun i => h (k i)) (fun i => t (k i)) where
  pos _ := ht.pos _
  length := ht.length.comp k
  inv := ht.inv.comp k

lemma diffusion_dwell (h : ι → Scale) {J : Set ℝ} (hJ : IsCompact J)
    (hv : ∀ x ∈ J, (0 : ℝ) < x) {ν : ι → ℝ} (hν : ∀ i, ν i ∈ J) :
    Diffusion h (fun i => ν i * (h i).dwell) := by
  have he i : √(ν i * (h i).dwell) = √(ν i) * (h i).val ^ 16 := by
    rw [Real.sqrt_mul (hv _ (hν i)).le, Scale.dwell, show 32 = 16 * 2 by rfl,
      pow_mul, Real.sqrt_sq (pow_pos (h i).pos _).le]
  constructor
  · exact fun i => mul_pos (hv _ (hν i)) (h i).dwell_pos
  · simp_rw [he]
    exact (Rate.on_compact Real.continuous_sqrt hJ hν).mul (Rate.power h 16)
  · obtain ⟨C, hC⟩ := hJ.exists_bound_of_continuousOn (Real.continuous_sqrt.continuousOn.inv₀
      (fun x hx => (Real.sqrt_pos.mpr (hv x hx)).ne'))
    have hc : Rate h 0 (fun i => (√(ν i))⁻¹) :=
      .bounded fun i => hC _ (hν i)
    simp_rw [he, mul_inv]
    exact hc.mul (Rate.power h (-16))

private lemma sector {t : ℝ} (ht : 0 < t) : t ∈ heatSector 1 :=
  ⟨ht.le, by rw [one_mul, Real.norm_of_nonneg ht.le]; exact le_rfl⟩

private lemma moment : ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    Integrable (fun y : R3 => ‖y‖ * ‖gaussianKernel t y‖) ∧
    (∫ y : R3, ‖y‖ * ‖gaussianKernel t y‖) ≤ C * √t := by
  obtain ⟨C, _, hC⟩ := integral_norm_iteratedPartialDeriv_gaussianKernel_le
    (𝕜 := ℝ) (d := 3) [] zero_le_one 1
  exact ⟨C, fun t ht => by simpa [Real.sqrt_eq_rpow] using hC ht (sector ht)⟩

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma heat_int {t : ℝ} (ht : 0 < t) {f : R3 → E}
    (hf : MemLp f 1 volume) (x) :
    Integrable (fun y => gaussianKernel t y • f (x - y)) :=
  integrable_heat ht le_rfl hf [] x

lemma Diffusion.approx [CompleteSpace E] (ht : Diffusion h t) {f : ι → R3 → E}
    (hf : ∀ i, MemLp (f i) 1 volume)
    {x : ι → R3} {a : ι → E} {L : ℝ} (hL : 0 ≤ L)
    (hle : ∀ i y, ‖f i (x i - y) - a i‖ ≤ L * ‖y‖) :
    Rate h 16 (fun i => heat (t i) (f i) (x i) - a i) := by
  obtain ⟨C, hC⟩ := moment
  refine ht.length.of_mul_le (C := L * C) fun i => ?_
  have hi := ht.pos i
  rw [KernelOperators.heat_eq hi, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  have hc : (∫ y : R3, gaussianKernel (t i) y • a i) = a i := by
    rw [integral_smul_const, integral_gaussianKernel hi, one_smul]
  obtain ⟨hm, hm'⟩ := hC _ hi
  rw [← hc, ← integral_sub (heat_int hi (hf i) _)
    ((integrable_gaussianKernel (z := t i) hi).smul_const _)]
  refine (norm_integral_le_of_norm_le (hm.const_mul L) (.of_forall fun y => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle i y) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm' hL

lemma Diffusion.fixed [CompleteSpace E] (ht : Diffusion h t) {a : R3 → E}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (x : ι → R3) :
    Rate h 16 (fun i => heat (t i) a (x i) - a (x i)) := by
  obtain ⟨C, hC⟩ := ha.lipschitzWith_of_hasCompactSupport hc (by simp)
  apply ht.approx (fun _ => ha.continuous.memLp_of_hasCompactSupport hc) C.coe_nonneg
  intro i y
  simpa using hC.norm_sub_le (x i - y) (x i)

private lemma gauss_pd (e : Fin 3) : ∃ C : ℝ, ∀ t : ℝ, 0 < t →
    Integrable (fun y => ‖partialDeriv e (gaussianKernel t) y‖) ∧
    (∫ y, ‖partialDeriv e (gaussianKernel t) y‖) ≤ C * (√t)⁻¹ := by
  obtain ⟨C, _, hC⟩ := integral_norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := ℝ) [e] (le_refl 0) 1
  refine ⟨C, fun t ht => ?_⟩
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
  simpa [iteratedPartialDeriv_cons, neg_div] using hC ht (sector ht)

private lemma shift_bound (e : Fin 3) : ∃ C : ℝ,
    ∀ {t : ℝ}, 0 < t → ∀ {f : R3 → E}, MemLp f 1 volume →
      ∀ {M : ℝ}, (∀ y, ‖f y‖ ≤ M) → ∀ x (z : ℝ),
        ‖heat t f (x + z • unitVec e) - heat t f x‖ ≤
          M * (C * (√t)⁻¹) * ‖z‖ := by
  obtain ⟨C, hC⟩ := gauss_pd e
  refine ⟨C, ?_⟩
  intro t ht f hf M hM x z
  have hs := (contDiff_heat (z := t) ht le_rfl hf).differentiable (by simp)
  have hd (r : ℝ) : HasDerivAt (fun r => heat t f (x + r • unitVec e))
      (partialDeriv e (heat t f) (x + r • unitVec e)) r := by
    have hp : HasDerivAt (fun r : ℝ => x + r • unitVec e) (unitVec e) r := by
      simpa using ((hasDerivAt_id r).smul_const (unitVec e : R3)).const_add x
    exact (hs _).hasFDerivAt.comp_hasDerivAt _ hp
  obtain ⟨hi, hi'⟩ := hC t ht
  have hb y : ‖partialDeriv e (heat t f) y‖ ≤ M * (C * (√t)⁻¹) := by
    have h := iteratedPartialDeriv_heat (z := t) ht le_rfl hf [e] y
    simp only [iteratedPartialDeriv_cons, iteratedPartialDeriv_nil] at h
    rw [h]
    refine (norm_integral_le_of_norm_le (hi.const_mul M) (.of_forall fun r => ?_)).trans ?_
    · rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hi' ((norm_nonneg _).trans (hM x))
  have h' := convex_univ (𝕜 := ℝ) (E := ℝ)
  simpa only [zero_smul, add_zero, sub_zero] using h'.norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hd r).differentiableAt)
    (fun r _ => (hd r).deriv.symm ▸ hb _) (mem_univ 0) (mem_univ z)

/-- Near-anticorrelation on a shift much smaller than the diffusion length
forces damping. After heating, we know the shifted function is close to
the original (by the derivative estimate), and also to its negative (by
anticorrelation). -/
lemma Diffusion.damp (ht : Diffusion h t) (e : Fin 3)
    {f : ι → R3 → E} (hf : ∀ i, MemLp (f i) 1 volume)
    (hb : Rate (fun i : ι × R3 => h i.1) 0 (fun i => f i.1 i.2))
    {z : ι → ℝ} (hz : Rate h 17 z)
    (hs : Rate (fun i : ι × R3 => h i.1) 1
      (fun i => f i.1 (i.2 + z i.1 • unitVec e) + f i.1 i.2))
    (x : ι → R3) :
    Rate h 1 (fun i => heat (t i) (f i) (x i)) := by
  let a i := heat (t i) (f i) (x i)
  let b i := heat (t i) (f i) (x i + z i • unitVec e)
  have hd : Rate h 1 (fun i => b i - a i) := by
    obtain ⟨M, _, hb⟩ := hb
    simp only [zpow_zero, mul_one] at hb
    obtain ⟨C, hC⟩ := shift_bound (E := E) e
    refine ((Rate.const h M).mul ((Rate.const h C).mul ht.inv)).bil hz fun i =>
      (hC (ht.pos i) (hf i) (fun y => hb (i, y)) (x i) (z i)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have hp : Rate h 1 (fun i => b i + a i) := by
    obtain ⟨C, _, hs⟩ := hs
    refine Rate.mk (C := C) fun i => ?_
    let g y := f i (y + z i • unitVec e) + f i y
    have hi := ht.pos i
    have he : b i + a i = heat (t i) g (x i) := by
      unfold b a
      rw [KernelOperators.heat_eq hi, KernelOperators.heat_eq hi, KernelOperators.heat_eq hi,
        ← integral_add (heat_int hi (hf i) _) (heat_int hi (hf i) _)]
      simp only [g, ← smul_add, add_sub_right_comm]
    rw [he]
    exact norm_heat_le hi.le (fun y => hs (i, y)) _
  change Rate h 1 a
  refine ((Rate.const h (1 / 2 : ℝ)).smul (hp.sub hd)).congr fun i => ?_
  module

end

private def Scale.shift (h : Scale) := π * h.val ^ (17 : ℤ)

variable {e : Fin 3} {S : Set R3}

private lemma mode_shift (e : Fin 3) (h : Scale) (x : R3) :
    mode e h.freq (x + h.shift • unitVec e) = -mode e h.freq x := by
  have : h.freq * h.shift = π := by
    unfold Scale.freq Scale.shift
    rw [mul_left_comm, ← zpow_add₀ h.pos.ne']
    norm_num
  simp [mode, mul_add, this]

lemma Rate.lip_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : R3 → E}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {n} {x y : ι → R3} (hd : Rate h n (fun i => x i - y i)) :
    Rate h n (fun i => a (x i) - a (y i)) := by
  obtain ⟨C, hC⟩ := ha.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact hd.of_mul_le fun _ => hC.norm_sub_le _ _

namespace Front
variable {d : Stencil e S} (F : Front d)

/-- At order zero in `s`, the ripple is a linear combination of cosine
and sine with fixed smooth amplitudes. -/
private lemma shift_init (h : ι → Scale) (x : ι → R3) :
    Rate h 17 (fun i =>
      F.regular (osc e 0 (h i).freq (x i + (h i).shift • unitVec e)) +
      F.regular (osc e 0 (h i).freq (x i))) := by
  let y i := x i + (h i).shift • unitVec e
  have hd : Rate h 17 (fun i => x i - y i) :=
    (((Rate.const h π).mul (Rate.power h 17)).smul
      (Rate.const _ (unitVec e : R3))).neg.congr (by simp [y, Scale.shift])
  have hb {X : R3 → R3} (hs : ContDiff ℝ ∞ X) (hc : Function.support X ⊆ S) :
      Rate h 17 (fun i => d.da (x i) (X (x i)) - d.da (y i) (X (y i))) := by
    apply hd.lip_sub (d.da_smooth.clm_apply hs)
    exact .of_support_subset_isCompact d.compact
      fun z hz => hc (fun h => hz (by simp only [h, map_zero]))
  have hp : Rate h 0 (fun i => (mode e (h i).freq (x i)).1) :=
    .bounded fun _ => Real.abs_cos_le_one _
  have hq : Rate h 0 (fun i => (mode e (h i).freq (x i)).2) :=
    .bounded fun _ => Real.abs_sin_le_one _
  refine ((hp.smul (hb d.X_smooth d.X_supp)).add
    (hq.smul (hb d.Y_smooth d.Y_supp))).congr fun i => ?_
  simp only [regular_init, Stencil.wave, Stencil.frozen, mode_shift,
    Prod.fst_neg, Prod.snd_neg, map_add, map_smul, map_neg, neg_smul, smul_sub, y]
  abel

/-- Regular term `R` in the expansion (not limited to the vertical),
to which we apply damping. -/
private def ripple (h : Scale) (x : R3) := F.regular (osc e h.step h.freq x)

private lemma mem_ripple (h) : MemLp (F.ripple h) 1 volume :=
  (F.regular_sm.comp (smooth_osc ..)).continuous.memLp_of_hasCompactSupport
    (.of_support_subset_isCompact d.compact
      (Function.support_subset_iff'.mpr fun _ hx => (F.outside _ _ _ hx).1))

private lemma step_le (h : ι → Scale) (i : ι) :
    |(h i).step| ≤ (h i).step :=
  (abs_of_pos (h i).step_pos).le

private lemma regular_ripple (h : ι → Scale) (x : ι → R3) :
    Rate h 0 (fun i => F.ripple (h i) (x i)) :=
  .osc_supp e F.regular_sm.continuous (step_le h) d.compact
    (fun _ _ _ hy => (F.outside _ _ _ hy).1) x

private lemma shift_ripple (h : ι → Scale) (x : ι → R3) :
    Rate h 1 (fun i => F.ripple (h i) (x i + (h i).shift • unitVec e) +
      F.ripple (h i) (x i)) := by
  have hd := Rate.osc_sub e F.regular_sm (step_le h) d.compact
    (fun _ _ _ hy => (F.outside _ _ _ hy).1)
  let y i := x i + (h i).shift • unitVec e
  refine ((((hd y).add (hd x)).add
    ((F.shift_init h x).mono (by decide))).mono (by decide)).congr fun i => ?_
  unfold ripple y
  abel

/-- Velocity to pull back after diffusion, minus seed, before any projection. -/
def spill (h : Scale) (t : ℝ) (x : R3) :=
  heat t (F.profile h h.step) x - h.val • d.a x

lemma mem_profile (h s) : MemLp (F.profile h s) 1 volume :=
  (F.profile_sm ..).continuous.memLp_of_hasCompactSupport
    (.of_support_subset_isCompact d.compact (F.profile_supp ..))

lemma profile_rate (h : ι → Scale) (x : ι → R3) :
    Rate h 0 (fun i => F.profile (h i) (h i).step (x i)) := by
  have hh := Rate.compact_supp (h := h) d.half_sm.continuous d.compact d.half_supp x
  exact (((F.profile_sub_rate (step_le h) x).mono (by decide)).add hh).congr (by simp)

private lemma heat_ripple (ht : Diffusion h t) (x : ι → R3) :
    Rate h 1 (fun i => heat (t i) (F.ripple (h i)) (x i)) :=
  ht.damp e (fun _ => F.mem_ripple _) (F.regular_ripple _ Prod.snd)
    ((Rate.const h π).mul (Rate.power h 17)) (F.shift_ripple _ Prod.snd) x

private lemma heat_linear {t : ℝ} (ht : 0 < t) {f g r : R3 → R3}
    (hf : MemLp f 1 volume) (hg : MemLp g 1 volume) (hr : MemLp r 1 volume)
    (A : R3 →L[ℝ] R3) (c s : ℝ)
    (hl : ∀ x, A (f x) = A (c • (g x + s • r x))) (x) :
    A (heat t f x) = A (c • (heat t g x + s • heat t r x)) := by
  have hi : Integrable (fun y => s • gaussianKernel t y • r (x - y)) :=
    (heat_int ht hr x).smul s
  have hc : Integrable
    (fun y => c • (gaussianKernel t y • g (x - y) + s • gaussianKernel t y • r (x - y))) :=
    ((heat_int ht hg x).add hi).smul c
  rw [KernelOperators.heat_eq ht, KernelOperators.heat_eq ht,
    KernelOperators.heat_eq ht, ← integral_smul,
    ← integral_add (heat_int ht hg _) hi, ← integral_smul,
    ← A.integral_comp_comm (heat_int ht hf _), ← A.integral_comp_comm hc]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  dsimp only
  rw [map_smul, hl, ← map_smul, smul_comm _ c, smul_add (gaussianKernel t y), smul_comm _ s]

private lemma stretch {t : ℝ} (ht : 0 < t) (h : Scale) (A : R3 →L[ℝ] R3)
    (hv : A (unitVec e) = 0) (x) :
    A (F.spill h t x) =
      A (h.val • ((heat t d.a x - d.a x) + h.step • heat t (F.ripple h) x)) := by
  have ha : MemLp d.a 1 volume := d.a_smooth.continuous.memLp_of_hasCompactSupport
    (.of_support_subset_isCompact d.compact d.a_supp)
  rw [spill, map_sub, heat_linear ht (F.mem_profile ..) ha (F.mem_ripple h) A h.val h.step]
  · rw [← map_sub, ← smul_sub, add_sub_right_comm]
  · intro y; rw [profile, map_add, map_smul A _ (unitVec e), hv, smul_zero, add_zero]; rfl

/-- Damping pays for even the largest stretch of non-vertical components. -/
lemma stretch_rate (ht : Diffusion h t) {A : ι → R3 →L[ℝ] R3}
    (hA : Rate h (-9) A) (hv : ∀ i, A i (unitVec e) = 0) (x : ι → R3) :
    Rate h 1 (fun i => A i (F.spill (h i) (t i) (x i))) := by
  simp_rw [fun i => F.stretch (ht.pos i) _ _ (hv i)]
  have ha := ht.fixed d.a_smooth (.of_support_subset_isCompact d.compact d.a_supp) x
  have hr := (Rate.step (step_le h)).smul (F.heat_ripple ht x)
  exact hA.apply ((Rate.scale h).smul ((ha.mono (by decide)).add hr))

lemma spill_far (ht : Diffusion h t) {K : Set R3} (hc : IsClosed K) (hd : Disjoint S K)
    {x : ι → R3} (hx : ∀ i, x i ∈ K) :
    Rate h 16 (fun i => F.spill (h i) (t i) (x i)) := by
  have ha i : d.a (x i) = 0 :=
    Function.support_subset_iff'.mp d.a_supp _ (disjoint_right.mp hd (hx i))
  simp only [spill, ha, smul_zero]
  obtain ⟨δ, hδ, hs⟩ := d.compact.exists_cthickening_subset_open
    hc.isOpen_compl (disjoint_left.mp hd)
  obtain ⟨C, hC, hb⟩ := F.profile_rate (fun i : ι × R3 => h i.1) Prod.snd
  simp only [zpow_zero, mul_one] at hb
  apply ht.approx (fun i => F.mem_profile ..) (div_pos hC hδ).le
  intro i y
  rw [sub_zero]
  rcases le_total δ ‖y‖ with hy | hy
  · exact (hb (i, x i - y)).trans ((div_mul_cancel₀ C hδ.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hy (div_pos hC hδ).le))
  · have hz : F.profile (h i) (h i).step (x i - y) = 0 := by
      by_contra he
      exact hs (mem_cthickening_of_dist_le (x i) _ _ _ (F.profile_supp _ _ he)
        (by simpa [dist_eq_norm] using hy)) (hx i)
    rw [hz, norm_zero]
    positivity

lemma spill_sub_half (ht : Diffusion h t) (x : ι → R3) :
    Rate h 1 (fun i => F.spill (h i) (t i) (x i) - d.half (x i)) := by
  have hc := HasCompactSupport.of_support_subset_isCompact d.compact d.half_supp
  have hu := ht.fixed d.half_sm hc x
  have ha := (Rate.scale h).smul (Rate.compact_supp d.a_smooth.continuous d.compact d.a_supp x)
  have hd : Rate h 1 (fun i => heat (t i) (F.profile (h i) (h i).step) (x i) -
      heat (t i) d.half (x i)) := by
    obtain ⟨C, _, hb⟩ := F.profile_sub_rate (step_le (fun i : ι × R3 => h i.1)) Prod.snd
    refine Rate.mk (C := C) fun i => ?_
    rw [← Pi.sub_apply, ← heat_sub_of_memLp (z := t i) (ht.pos i) le_rfl (F.mem_profile ..)
      (d.half_sm.continuous.memLp_of_hasCompactSupport hc)]
    exact norm_heat_le (ht.pos i).le (fun y => hb (i, y)) _
  refine ((hd.add (hu.mono (by decide))).sub ha).congr fun i => ?_
  rw [sub_add_sub_cancel, spill, sub_right_comm]

/-- On the patch itself the large derivative is invisible to vertical
covectors. On other patches this need not be so, but heat is local to
much better than the required accuracy. -/
lemma spill_pull_error (ht : Diffusion h t)
    {x y : ι → R3} (hd : Rate h 8 (fun i => y i - x i))
    {A : ι → R3 →L[ℝ] R3} (hA : Rate h (-9) A)
    {K : Set R3} (hc : IsClosed K) (hK : Disjoint S K)
    (hv : ∀ i, y i ∉ K → A i (unitVec e) = unitVec e) :
    Rate h 1 (fun i => A i (F.spill (h i) (t i) (y i)) - F.spill (h i) (t i) (x i)) := by
  have hj := hA.sub ((Rate.const h (ContinuousLinearMap.id ℝ R3)).mono (by decide))
  have hs : Rate h 1 (fun i =>
      (A i - ContinuousLinearMap.id ℝ R3) (F.spill (h i) (t i) (y i))) := by
    apply Rate.cases (fun i => y i ∈ K)
    · exact ((hj.comp Subtype.val).apply (F.spill_far (ht.comp Subtype.val)
        hc hK (fun i => i.prop))).mono (by decide)
    · exact F.stretch_rate (ht.comp Subtype.val) (hj.comp Subtype.val)
        (fun i => sub_eq_zero.mpr (hv _ i.prop)) _
  have hd' := hd.lip_sub d.half_sm (.of_support_subset_isCompact d.compact d.half_supp)
  refine (((hs.add (F.spill_sub_half ht y)).add (hd'.mono (by decide))).sub
    (F.spill_sub_half ht x)).congr fun i => ?_
  rw [sub_apply, ContinuousLinearMap.id_apply, sub_add_sub_cancel, sub_add_sub_cancel,
    sub_sub_sub_cancel_right]

end Front
end VorticityPreparation.ClosedMotion

end

end OAI.MathematicalPhysics.NavierStokes
