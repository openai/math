module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.PM.Scene
public import OAI.Analysis.VectorCalculus.Pullback
public import OAI.Analysis.VectorCalculus.LieDerivative
public import OAI.Analysis.VectorCalculus.TimeDerivative
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.Calculus.RightDerivative.Calculus

/-! # Both equations in cell coordinates

Regularity on the work patch. Taking the curl equation requires
commuting the right time derivative with the spatial derivative;
in particular we keep track of joint continuity (including spatial
derivatives) and its right-time version for the RHS.

`Scene.rhs`, `Scene.cont_rhs`, `Scene.dynamics` are the main interface here.
`commute_integral` will also be used directly in `Variation`.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.PM

/-! ## Commuting right time derivatives

Two basic lemmas for spatial derivatives and for integrals.
Joint continuity of the would-be time derivative (from right in
time) suffices, with one joint spatial derivative when commuting
with spatial derivatives. No additional bounds needed: to
justify a right derivative at any given time, we can first
localize to a short right interval.
-/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {t : ℝ} {I : Set ℝ} {S : Set E} {x : E}

abbrev right (f : ℝ → E → F) := f ∘ TimeR.time
abbrev rightSpan (I : Set ℝ) (S : Set E) := (TimeR.time ⁻¹' I) ×ˢ S

variable {f g : ℝ → E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private lemma uniform {K : Set E} (hI : I.OrdConnected) (ht : t ∈ I)
    (hc : IsCompact K)
    (hg : ContinuousOn (Function.uncurry (right g)) (rightSpan I K))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[I ∩ Ici t] t, ∀ r ∈ Icc t s, ∀ x ∈ K, ‖g r x - g t x‖ ≤ ε := by
  let T := TimeR.mk t
  have ha : ∀ᶠ s in 𝓝 T, ∀ x ∈ K, (s, x) ∈ rightSpan I K →
      ‖g s.time x - g t x‖ ≤ ε := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have hd := hg.sub <| hg.comp (f := fun z : TimeR × E => (T, z.2))
      (continuousOn_const.prodMk continuousOn_snd) (fun _ hz => ⟨ht, hz.2⟩)
    rw [← eventually_nhdsWithin_iff]
    exact (hd.norm (T, x) ⟨ht, hx⟩) (ge_mem_nhds (by simpa using hε))
  rw [TimeR.nhds_eq, eventually_map] at ha
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.mp ha
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t hδ)]
    with s hs hd r hr x hx
  have hb : dist r t < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact (sub_le_sub_right hr.2 _).trans_lt ((le_abs_self _).trans_lt (mem_ball.mp hd))
  exact h ⟨hb, hr.1⟩ x hx ⟨hI.out ht hs.1 hr, hx⟩

lemma commute_fderiv [ProperSpace E] (hI : I.OrdConnected) (hS : IsOpen S)
    (hf : SpatialContDiffOn 1 f (I ×ˢ S)) (hg : SpatialContDiffOn 1 (right g) (rightSpan I S))
    (hd : ∀ x ∈ S, HasDerivR (fun t => f t x) (fun t => g t x) I)
    (hx : x ∈ S) :
    HasDerivR (fun t => fderiv ℝ (f t) x) (fun t => fderiv ℝ (g t) x) I := by
  refine ⟨(hf.continuousOn_fderiv le_rfl).comp
    (f := fun t => (t, x)) (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hx⟩),
    fun t ht => hasDerivWithinAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)⟩
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hx)
  have du := uniform (g := fun t => fderiv ℝ (g t)) hI ht (isCompact_closedBall x δ)
    ((hg.continuousOn_fderiv le_rfl).mono (prod_mono Subset.rfl hb)) hε
  have hf' {t} (ht : t ∈ I) :=
    ((hf.smooth ⟨ht, hx⟩).differentiableAt (by simp)).hasFDerivAt
  have hg' {t} (ht : t ∈ I) {y} (hy : y ∈ S) : DifferentiableAt ℝ (g t) y :=
    (hg.smooth (t := ⟨t⟩) ⟨ht, hy⟩).differentiableAt (by simp)
  filter_upwards [du, self_mem_nhdsWithin] with s hs hsi
  have hm := hI.out ht hsi.1
  refine (((hf' hsi.1).sub (hf' ht)).sub
    ((hg' ht hx).hasFDerivAt.const_smul (s - t))).le_of_lip' (by positivity) ?_
  filter_upwards [closedBall_mem_nhds x hδ] with y hy
  have hj : ∀ r ∈ Icc t s, ‖(g r y - g r x) - (g t y - g t x)‖ ≤ ε * ‖y - x‖ := by
    intro r hr
    rw [sub_sub_sub_comm]
    exact (convex_closedBall x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun _ hz => ((hg' (hm hr) (hb hz)).hasFDerivAt.sub
        (hg' ht (hb hz)).hasFDerivAt).hasFDerivWithinAt)
      (hs r hr) (mem_closedBall_self hδ.le) hy
  have hh := (((hd y (hb hy)).sub (hd x hx)).mono hm).increment hsi.2
    (fun _ hs => hj _ (Ico_subset_Icc_self hs))
  dsimp at hh ⊢
  rw [sub_sub_sub_comm (f s y), smul_sub, sub_sub_sub_comm] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr hsi.2), mul_right_comm]
  exact hh

omit [NormedSpace ℝ E] in
lemma commute_integral [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (hI : I.OrdConnected) (hc : IsCompact S)
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ S))
    (hg : ContinuousOn (Function.uncurry (right g)) (rightSpan I S))
    (hd : ∀ x ∈ S, HasDerivR (fun t => f t x) (fun t => g t x) I) :
    HasDerivR (fun t => ∫ x in S, f t x ∂μ) (fun t => ∫ x in S, g t x ∂μ) I := by
  constructor
  · exact continuousOn_compact_integral (g := fun x t => f t x) hc
      (hf.comp (f := Prod.swap) (continuousOn_snd.prodMk continuousOn_fst)
        (fun _ hx => ⟨hx.2, hx.1⟩))
  intro t ht
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let c := ε / (1 + μ.real S)
  have hc' : 0 < c := by unfold c; positivity
  have hi {t} (ht : t ∈ I) : IntegrableOn (f t) S μ :=
    (hf.comp (f := fun x => (t, x)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht, hx⟩)).integrableOn_compact hc
  have hj : IntegrableOn (g t) S μ :=
    (hg.comp (f := fun x => (TimeR.mk t, x)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht, hx⟩)).integrableOn_compact hc
  filter_upwards [self_mem_nhdsWithin, uniform hI ht hc hg hc'] with s hs h
  rw [← integral_sub (hi hs.1) (hi ht), ← integral_smul,
    ← integral_sub (f := fun x => f s x - f t x) (g := fun x => (s - t) • g t x)
      (hi hs.1 |>.integrable.sub (hi ht)) (hj.integrable.smul (s - t))]
  refine (norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
    (fun x hx => ((hd x hx).mono (hI.out ht hs.1)).increment hs.2
      (fun _ hr => h _ (Ico_subset_Icc_self hr) x hx))).trans ?_
  rw [mul_right_comm, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hs.2)
  unfold c
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rw [mul_add]
  exact le_add_of_nonneg_left (by positivity)
end

/-! ## Cell pullbacks

We work in the work patch chart (only local). The impulse is pulled
as a one-form, so its curl pulls as a two-form. The constant-coefficient
physical Laplacian becomes a sum of squared Lie derivatives. Here we
make this precise for the impulse; the new second-order operator also
acts naturally on two-forms, since Lie and exterior derivative commute.
-/

open Screen
variable {p : TierBudgets}

namespace Scene
variable (l : Scene p) {t : ℝ} {y : R3}

section
variable {f g : R3 → R3}

lemma upM_pull (t f) :
    l.upM t f = fun y => l.adjust • pullOne (l.Φ t) f y := by
  funext y; rw [pullOne, jacobian_eq_fderiv, ofRealMat_real]; rfl

lemma curl_upM (hy : y ∈ l.S.dom) (hf : DifferentiableAt ℝ f (l.Φ t y)) :
    curl (l.upM t f) y = l.upW t (curl f) y := by
  rw [l.upM_pull, curl_op.const_smul, curl_pullOne ((l.smooth_Φ t hy).of_le
    (by decide)) hf]
  have he : pullTwo (l.Φ t) (curl f) y = _ := l.regular.pullTwo_eq l.F t (curl f) hy
  rw [he, smul_smul, show l.adjust * _ = p.a⁻¹ by payfund []]
  rfl

lemma curl_Z (ht : t ∈ l.I) (hy : y ∈ l.S.dom) :
    curl (l.Z false t) y = l.Z true t y :=
  l.curl_upM hy ((l.C1 ht).differentiable (by simp) _)

lemma up_dot (t f g) (hy : y ∈ l.S.dom) :
    dot (l.up t g y) (l.upM t f y) =
      l.adjust • dot (g (l.Φ t y)) (f (l.Φ t y)) := by
  rw [up, upM, pre, smul_apply, dot_smul_right, dot_comm, dot_transp, ← mul_apply_eq_comp,
    mat_mul_inverse (l.det_ne t hy), one_apply_eq_self, dot_comm, smul_eq_mul]

lemma diff_up (hy : y ∈ l.S.dom) (hf : DifferentiableAt ℝ f (l.Φ t y)) :
    DifferentiableAt ℝ (l.up t f) y :=
  (((contDiffAt_inverse (l.det_ne t hy)).comp y (l.smooth_J t hy)).differentiableAt
    (by simp)).clm_apply (hf.comp y (l.has_Φ t hy).differentiableAt)

lemma diff_upM (hy : y ∈ l.S.dom) (hf : DifferentiableAt ℝ f (l.Φ t y)) :
    DifferentiableAt ℝ (l.upM t f) y :=
  ((((transpCLM ℝ).differentiableAt.comp y ((l.smooth_J t hy).differentiableAt
    (by simp))).const_smul l.adjust)).clm_apply (hf.comp y (l.has_Φ t hy).differentiableAt)

lemma lie_up (hy : y ∈ l.S.dom) (hg : DifferentiableAt ℝ g (l.Φ t y))
    (hf : DifferentiableAt ℝ f (l.Φ t y)) :
    lieOne (l.up t g) (l.upM t f) y = l.upM t (lieOne g f) y := by
  have he := Eventually.mono (l.valid.domain.mem_nhds hy)
    (fun _ hy => l.up_dot t f g hy)
  rw [lieOne_eq (l.diff_up hy hg) (l.diff_upM hy hf), l.curl_upM hy hf]
  conv_rhs => rw [upM, lieOne_eq hg hf, map_add, l.pre_cross t hy]
  apply congrArg₂
  · rfl
  · rw [grad_op.congr he, grad_op.const_smul, ← pullOne_grad
      (l.has_Φ t hy).differentiableAt (differentiableAt_dot hg hf),
        pullOne, ofRealMat_real, jacobian_eq_fderiv]; rfl

def ray (t) (i : Fin 3) := fun y => l.Y t y (unitVec i)

lemma ray_eq (t i) :
    l.ray t i = l.up t (fun _ => p.V⁻¹ • unitVec i) := by
  funext y
  rw [up, map_smul]; rfl

lemma divg_ray (t i) (hy : y ∈ l.S.dom) : coordDivergence (l.ray t i) y = 0 := by
  rw [l.ray_eq]
  exact (l.regular.divg_pull l.F t hy (differentiableAt_const _)).trans (coordDivergence_op.const _ _)

lemma ray_up (hy : y ∈ l.S.dom) (hf : DifferentiableAt ℝ f (l.Φ t y)) (i) :
    lieOne (l.ray t i) (l.upM t f) y = p.V⁻¹ • l.upM t (partialDeriv i f) y := by
  rw [l.ray_eq, l.lie_up hy (differentiableAt_const _) hf, upM, lieOne_op.const_left,
    advect_eq_fderiv, map_smul, map_smul]; rfl

lemma ray_twice (t) (hy : y ∈ l.S.dom) (hf : ContDiff ℝ 2 f) (i) :
    lieOne (l.ray t i) (lieOne (l.ray t i) (l.upM t f)) y =
      p.V⁻¹ ^ 2 • l.upM t (partialDeriv i (partialDeriv i f)) y := by
  have he := Eventually.mono (l.valid.domain.mem_nhds hy)
    (fun _ hx => l.ray_up (t := t) hx (hf.differentiable (by decide) _) i)
  have hp : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv hf i le_rfl
  rw [lieOne_op.congr EventuallyEq.rfl he, lieOne_op.const_smul_right,
    l.ray_up hy (hp.differentiable (by decide) _), smul_smul, sq]

def lie : Bool → (R3 → R3) → (R3 → R3) → R3 → R3
  | false => lieOne
  | true => lieTwo

def visc := p.V ^ 2 * l.ν

/-- Pulled diffusion term. -/
def conduction (b : Bool) (t) (y) :=
  l.visc • ∑ i, lie b (l.ray t i) (lie b (l.ray t i) (l.Z b t)) y

lemma conduction_m (ht : t ∈ l.I) (hy : y ∈ l.S.dom) :
    l.conduction false t y = l.pre t y (l.ν • coordLaplacian (l.m t) (l.Φ t y)) := by
  have hf := (l.valid.reg.slice t ht).smooth
  simp_rw [conduction, lie, l.ZM, l.ray_twice _ hy (hf.of_le (by decide)), upM]
  rw [← Finset.smul_sum, ← map_sum, smul_smul, coordLaplacian, map_smul]
  congr 1
  unfold visc
  field_simp [show p.V ≠ 0 by payfund []]

def leak : Bool → ℝ → R3 → R3
  | false, t => l.upM t (l.err t)
  | true, t => l.upW t (curl (l.err t))

def source : Bool → ℝ → R3 → R3
  | false, t => fun y => cross (l.u t y) (l.Z true t y)
  | true, t => fun y => -lieTwo (l.u t) (l.Z true t) y

/-- Time derivative in cell coordinates. -/
def rhs (b : Bool) (t) (y) :=
  l.conduction b t y - lie b (l.wind t) (l.Z b t) y +
    l.source b t y + l.leak b t y

lemma source_m (t) (hy : y ∈ l.S.dom) :
    l.source false t y = l.pre t y
      (cross (l.vel t (l.Φ t y)) (curl (l.m t) (l.Φ t y))) := by
  conv_rhs => rw [cross_skew, map_neg, l.pre_cross t hy, ← cross_skew]
  rfl

lemma diff_v (ht : t ∈ l.I) : ContDiff ℝ 2 (l.v t) :=
  ((l.driven.reg.cxPer l.L_pos).slice ⟨t⟩ ht).smooth

private lemma rhs_m (ht : t ∈ l.I) (hy : y ∈ l.S.dom) :
    l.rhs false t y = l.pre t y
      (l.ν • coordLaplacian (l.m t) (l.Φ t y) - lieOne (l.v t) (l.m t) (l.Φ t y) +
        (cross (l.vel t (l.Φ t y)) (curl (l.m t) (l.Φ t y)) + l.err t (l.Φ t y))) := by
  rw [rhs, conduction_m l ht hy, lie, l.wind_eq, l.ZM,
    l.lie_up hy ((l.diff_v ht).differentiable (by decide) _)
      ((l.C1 ht).differentiable (by decide) _), source_m l t hy]
  rw [map_add, map_add, map_sub, ← add_assoc]; rfl

lemma J_time (t) (hy : y ∈ l.S.dom) :
    HasDerivAt (fun s => l.J s y)
      (fderiv ℝ (l.F.velocity t) (l.Φ t y) * l.J t y) t := by
  unfold J
  simp_rw [l.regular.D_eq l.F _ hy, ← mul_assoc]
  exact (l.F.hasDerivAt_D t _).mul_const _

lemma pre_time (t) (hy : y ∈ l.S.dom) :
    HasDerivAt (fun s => l.pre s y)
      (l.pre t y * transp (fderiv ℝ (l.F.velocity t) (l.Φ t y))) t := by
  rw [pre, smul_mul_assoc, ← transp_mul]
  exact (((transpCLM ℝ).hasFDerivAt.comp_hasDerivAt t
    (l.J_time t hy)).const_smul l.adjust)

private lemma pull_time (ht : t ∈ l.I) (hy : y ∈ l.S.dom)
    {d : R3}
    (hd : HasDerivWithinAt (fun s => l.m s (l.Φ t y)) d (l.I ∩ Ici t) t) :
    HasDerivWithinAt (fun s => l.Z false s y)
      (l.pre t y (d + lieOne (l.F.velocity t) (l.m t) (l.Φ t y))) (l.I ∩ Ici t) t := by
  have hm := l.valid.reg.toSpatialContDiffOn.of_le (show (1 : ℕ∞ω) ≤ 3 by decide)
  have hf : HasDerivAt (fun s => l.Φ s y) (l.F.velocity t (l.Φ t y)) t :=
    l.F.hasDerivAt _ _
  have hx := (hm.hasDeriv_comp_iff (p := id) ht univ_mem
    (tendsto_id.mono_right (nhdsWithin_mono _ inter_subset_left))
    hf.hasDerivWithinAt d).mpr hd
  have hd' := (l.pre_time t hy).hasDerivWithinAt.clm_apply hx
  dsimp only [id] at hd'
  rw [mul_apply_eq_comp, ← map_add, add_comm _ (d + _), add_assoc] at hd'
  rw [lieOne, jacobian_eq_fderiv, advect_eq_fderiv]
  exact hd'

lemma rhs_deriv_m (ht : t ∈ l.I) (hy : y ∈ l.S.dom) :
    HasDerivWithinAt (fun s => l.Z false s y) (l.rhs false t y)
      (l.I ∩ Ici t) t := by
  have h := l.pull_time ht hy ((l.driven.impulse (l.Φ t y)).deriv t ht)
  dsimp only at h
  rw [Pi.add_apply, lieOne_op.add_left_pi
    ((l.F.smooth_velocity_at t).differentiable (by simp) _)
    ((l.diff_v ht).differentiable (by decide) _)] at h
  rw [l.rhs_m ht hy]
  convert h using 2
  abel

end

/-! ## Regularity and curl -/

def coeff : Bool → (Mat 3 3 →L[ℝ] Mat 3 3)
  | false => transpCLM ℝ
  | true => lieTwoCoeff 3 ℝ

lemma lie_op (b) : IsTrAdv (lie b) (coeff b) := by
  cases b
  · exact lieOne_op
  · exact lieTwo_op

lemma lie_eq (b u f x) :
    lie b u f x = fderiv ℝ f x (u x) + coeff b (fderiv ℝ u x) (f x) := by
  rw [(lie_op b).apply, advect_eq_fderiv, jacobian_eq_fderiv]

variable {T : Type} [TopologicalSpace T] {D : Set (T × R3)} {u f : T → R3 → R3} {k : ℕ∞ω}

lemma cx_lie (b) (hu : SpatialContDiffOn (k + 1) u D) (hf : SpatialContDiffOn (k + 1) f D) :
    SpatialContDiffOn k (fun t => lie b (u t) (f t)) D := by
  simp only [funext (lie_eq _ _ _)]
  exact ((hf.fderiv le_rfl).clm_apply (hu.of_le le_self_add)).add
    (((hu.fderiv le_rfl).postcomp (coeff b) (coeff b).contDiff).clm_apply
      (hf.of_le le_self_add))

lemma cx_sum (f : Fin 3 → T → R3 → R3)
    (hf : ∀ i, SpatialContDiffOn k (f i) D) : SpatialContDiffOn k (fun t x => ∑ i, f i t x) D := by
  simp only [Fin.sum_univ_three]
  exact ((hf _).add (hf _)).add (hf _)

lemma curl_per :
    CxPer 2 l.L (fun t => curl (l.m t)) l.I :=
  l.valid.reg.lin l.L_pos BUCLin.curl le_rfl

lemma vel_per [KernelTheory] : CxPer 2 l.L l.vel l.I := l.curl_per.biotSavart l.L_pos

/-! ### Continuity -/

/-- Screen regular on this region (possibly larger, e.g. for Cartesian). -/
def Ext (S : Set R3) :=
  Screen.Regular {l.S with dom := S} l.s.h

lemma domain : l.Ext l.S.dom := l.regular
lemma whole (ho : l.o ≠ .finish) : l.Ext univ := by
  rw [Ext, l.valid.cart ho]
  exact regular_cart_aux l.h_pos isOpen_univ

namespace Ext

variable {l} {S} (h : l.Ext S)
include h

lemma place : SpatialContDiffOn ∞ l.Φ (l.I ×ˢ S) :=
  (cxOn_of_contDiffOn (h.joint_place l.F) h.domain).mono
    (prod_mono (subset_univ _) Subset.rfl)

lemma jacobian : SpatialContDiffOn ∞ l.J (l.I ×ˢ S) :=
  (cxOn_of_contDiffOn (h.joint_D l.F) h.domain).mono
    (prod_mono (subset_univ _) Subset.rfl)

lemma inv : SpatialContDiffOn ∞ (fun t x => (l.J t x).inverse) (l.I ×ˢ S) :=
  (cxOn_of_contDiffOn (h.joint_inv l.F) h.domain).mono
    (prod_mono (subset_univ _) Subset.rfl)

lemma pre : SpatialContDiffOn ∞ l.pre (l.I ×ˢ S) :=
  (cxOn_const _).smul (h.jacobian.postcomp _ (transpCLM ℝ).contDiff)

lemma co : SpatialContDiffOn ∞ l.co (l.I ×ˢ S) := (cxOn_const _).smul h.inv

lemma m : SpatialContDiffOn 3 (l.Z false) (l.I ×ˢ S) :=
  (h.pre.of_le (by decide)).clm_apply
    (l.valid.reg.toSpatialContDiffOn.comp (h.place.of_le (by decide)) (fun _ hx => ⟨hx.1, trivial⟩))

lemma pair (b) : SpatialContDiffOn 2 (l.Z b) (l.I ×ˢ S) := by
  cases b
  · exact h.m.of_le (by decide)
  · exact (h.co.of_le (by decide)).clm_apply
      (l.curl_per.toSpatialContDiffOn.comp (h.place.of_le (by decide)) (fun _ hx => ⟨hx.1, trivial⟩))

lemma cx_u [KernelTheory] : SpatialContDiffOn 2 l.u (l.I ×ˢ S) :=
  (h.inv.of_le (by decide)).clm_apply
    (l.vel_per.toSpatialContDiffOn.comp (h.place.of_le (by decide)) (fun _ hx => ⟨hx.1, trivial⟩))

end Ext

lemma cx_Y : SpatialContDiffOn ∞ l.Y (l.I ×ˢ l.S.dom) :=
  (cxOn_const _).smul l.domain.inv

lemma cx_ray (i) : SpatialContDiffOn ∞ (fun t => l.ray t i) (l.I ×ˢ l.S.dom) :=
  l.cx_Y.clm_apply (cxOn_const _)

lemma cx_source [KernelTheory] : SpatialContDiffOn 2 (l.source false) (l.I ×ˢ l.S.dom) :=
  (l.domain.cx_u.postcomp _ (crossCLM ℝ).contDiff).clm_apply (l.domain.pair true)

def flux (i : Fin 3) (t : ℝ) :=
  lieOne (l.ray t i) (lieOne (l.ray t i) (l.Z false t))

lemma cx_flux (i) : SpatialContDiffOn 1 (l.flux i) (l.I ×ˢ l.S.dom) :=
  cx_lie false ((l.cx_ray i).of_le (by decide))
    (cx_lie false ((l.cx_ray i).of_le (by decide)) l.domain.m)

lemma cx_conduction : SpatialContDiffOn 1 (l.conduction false) (l.I ×ˢ l.S.dom) :=
  (cxOn_const _).smul (cx_sum l.flux l.cx_flux)

abbrev RD := rightSpan l.I l.S.dom

lemma r_cx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → R3 → E} (h : SpatialContDiffOn k f (l.I ×ˢ l.S.dom)) :
    SpatialContDiffOn k (right f) l.RD :=
  h.param _ (TimeR.continuous_time.comp continuous_fst).continuousOn (fun _ hx => hx)

lemma cx_wind : SpatialContDiffOn 2 (right l.wind) l.RD := by
  rw [funext l.wind_eq]
  exact ((l.r_cx l.domain.inv).of_le (by decide)).clm_apply
    ((l.driven.reg.cxPer l.L_pos).toSpatialContDiffOn.comp
      ((l.r_cx l.domain.place).of_le (by decide)) (fun _ hx => ⟨hx.1, trivial⟩))

lemma cx_leak : SpatialContDiffOn 1 (right (l.leak false)) l.RD :=
  ((l.r_cx l.domain.pre).of_le (by decide)).clm_apply
    ((l.driven.err_reg.cxPer l.L_pos).toSpatialContDiffOn.comp
      ((l.r_cx l.domain.place).of_le (by decide)) (fun _ hx => ⟨hx.1, trivial⟩))

def drift (b : Bool) (t) := lie b (l.wind t) (l.Z b t)

lemma cx_drift (b) : SpatialContDiffOn 1 (right (l.drift b)) l.RD :=
  cx_lie b l.cx_wind (l.r_cx (l.domain.pair b))

lemma cx_rhs_m [KernelTheory] : SpatialContDiffOn 1 (right (l.rhs false)) l.RD :=
  (((l.r_cx l.cx_conduction).sub (l.cx_drift false)).add
    ((l.r_cx l.cx_source).of_le (by decide))).add l.cx_leak

/-! ### Taking the curl equation -/

variable (ht : t ∈ l.I) (hy : y ∈ l.S.dom)
include ht hy

lemma pair_reg (b) : ContDiffAt ℝ 2 (l.Z b t) y :=
  (l.domain.pair b).smooth ⟨ht, hy⟩

lemma u_reg [KernelTheory] : ContDiffAt ℝ 2 (l.u t) y :=
  l.domain.cx_u.smooth ⟨ht, hy⟩

lemma wind_reg : ContDiffAt ℝ 2 (l.wind t) y :=
  l.cx_wind.smooth (t := ⟨t⟩) ⟨ht, hy⟩

lemma ray_reg (i) : ContDiffAt ℝ ∞ (l.ray t i) y :=
  (l.cx_ray i).smooth ⟨ht, hy⟩

lemma curl_near : curl (l.Z false t) =ᶠ[𝓝 y] l.Z true t :=
  Eventually.mono (l.valid.domain.mem_nhds hy) fun _ hx => l.curl_Z ht hx

lemma divg_W : coordDivergence (l.Z true t) y = 0 := by
  rw [← coordDivergence_op.congr (l.curl_near ht hy), coordDivergence_curl (l.pair_reg ht hy false)]

private lemma curl_transport {u} (hu : ContDiffAt ℝ 2 u y) :
    curl (lieOne u (l.Z false t)) y = lieTwo u (l.Z true t) y := by
  rw [curl_lieOne hu (l.pair_reg ht hy false)]
  exact lieTwo_op.congr EventuallyEq.rfl (l.curl_near ht hy)

private lemma curl_flux (i) :
    curl (l.flux i t) y = lieTwo (l.ray t i) (lieTwo (l.ray t i) (l.Z true t)) y := by
  have hu := l.ray_reg ht hy i
  have hm := l.domain.m.smooth ⟨ht, hy⟩
  rw [flux, curl_lieOne (hu.of_le (by decide))
    (contDiffAt_trAdv lieOne_op (hu.of_le (by decide)) hm le_rfl)]
  refine lieTwo_op.congr EventuallyEq.rfl ?_
  filter_upwards [l.valid.domain.mem_nhds hy] with z hz
  exact l.curl_transport ht hz ((l.ray_reg ht hz i).of_le (by decide))

lemma curl_conduction :
    curl (l.conduction false t) y = l.conduction true t y := by
  change curl (fun x => l.visc • ∑ i, l.flux i t x) y = _
  rw [curl_op.const_smul, curl_op.sum (fun i _ => (l.cx_flux i).diff le_rfl ⟨ht, hy⟩)]
  simp_rw [l.curl_flux ht hy]
  rfl

lemma curl_leak :
    curl (l.leak false t) y = l.leak true t y := by
  have hf := ((l.driven.err_reg.cxPer l.L_pos).slice ⟨t⟩ ht).smooth
  exact l.curl_upM hy (hf.differentiable (by decide) _)

variable [KernelTheory]

lemma curl_source :
    curl (l.source false t) y = l.source true t y :=
  (neg_lieTwo_of_coordDivergence_zero ((l.u_reg ht hy).differentiableAt (by decide))
    ((l.pair_reg ht hy true).differentiableAt (by decide)) (l.divg_W ht hy)).symm

lemma curl_rhs : curl (l.rhs false t) y = l.rhs true t y := by
  have ha := l.cx_conduction.diff le_rfl ⟨ht, hy⟩
  have hb : DifferentiableAt ℝ (lieOne (l.wind t) (l.Z false t)) y :=
    (l.cx_drift false).diff (t := ⟨t⟩) le_rfl ⟨ht, hy⟩
  have hc := l.cx_source.diff (by decide) ⟨ht, hy⟩
  have he : DifferentiableAt ℝ (l.leak false t) y :=
    l.cx_leak.diff (t := ⟨t⟩) le_rfl ⟨ht, hy⟩
  change curl (l.conduction false t - lieOne (l.wind t) (l.Z false t) +
    l.source false t + l.leak false t) y = _
  rw [curl_op.add_pi ((ha.sub hb).add hc) he, curl_op.add_pi (ha.sub hb) hc,
    curl_op.sub_pi ha hb, l.curl_transport ht hy (l.wind_reg ht hy),
    l.curl_conduction ht hy, l.curl_source ht hy, l.curl_leak ht hy]; rfl

omit ht hy

lemma cont_rhs (b) : ContinuousOn (Function.uncurry (right (l.rhs b))) l.RD := by
  cases b
  · exact l.cx_rhs_m.continuousOn
  · exact (SpatialContDiffOn.diffOp l.cx_rhs_m curl_op (l := 0) le_rfl).continuousOn.congr
      (fun _ hx => (l.curl_rhs hx.1 hx.2).symm)

include hy

lemma dynamics (b) :
    HasDerivR (fun t => l.Z b t y) (fun t => l.rhs b t y) l.I := by
  have hd (y) (hy : y ∈ l.S.dom) :
      HasDerivR (fun t => l.Z false t y) (fun t => l.rhs false t y) l.I :=
    ⟨l.domain.m.continuousOn.comp (f := fun t => (t, y))
      (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, hy⟩),
      fun _ ht => l.rhs_deriv_m ht hy⟩
  cases b
  · exact hd y hy
  refine ((curl_op (𝕜 := ℝ)).hasDerivR (commute_fderiv ordConnected_Icc l.valid.domain
    (l.domain.m.of_le (by decide)) l.cx_rhs_m hd hy)).congr ?_ ?_
  · exact fun _ ht => (l.curl_Z ht hy).symm
  · exact fun _ ht => (l.curl_rhs ht hy).symm

end Scene

end VorticityPreparation.LayerGeneration.Purify.PM

end

end OAI.MathematicalPhysics.NavierStokes
