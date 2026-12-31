module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Ward.RenderWeakPatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

/-!
# Killing witnesses

We test for the absence of local symmetries on balls inside the horizon
in both chambers. `PrismWard` is the symmetric condition,
set up to transfer by the weak Killing stability theorem (`Coord.RobustAPI`)
when we have local W^{1,4} convergence on `wardRegion`.

Part of the site variant for IV; `W14` code adapted from `Cal.Site.Weak`.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions SmoothBranching.Ultra.Extensions

@[expose] public section

namespace Cal
open SmoothBranching
open _root_.Set _root_.Filter SmoothBranching.Cyl SmoothBranching.PRS SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise

/-- Exclusion of local homotheties. -/
def PrismWard (g : Fabric) : Prop :=
  ∀ (b : Bool) (t : ℝ) (y : V 3), rad y = 0.099 →
    let m := Coord.pullback ofI (met (face b g))
    Coord.NoHomothety m (Metric.ball (tx t y) 0.00001)

variable {g : Fabric}

lemma PrismWard.inner (h : PrismWard g) (t : ℝ) (y : V 3) (hy : rad y = 0.099) :
    Coord.NoHomothety (Coord.pullback ofI (met g)) (Metric.ball (tx t y) 0.00001) :=
  h false t y hy

lemma PrismWard.rev (h : PrismWard g) (b : Bool) : PrismWard (face b g) := by
  cases b
  · exact h
  intro c t y hy
  cases c
  · exact h true t y hy
  · rw [face_face]
    exact h false t y hy

/-- Testing region: away from both central axes. -/
def wardRegion : Set (V 4) :=
  {x | ∀ b, x ∈ into b '' {u | 0.098 < rad (sp u)}}

lemma wardRegion_subset : wardRegion ⊆ X := by
  intro x hx
  obtain ⟨u, -, rfl⟩ := hx false
  exact ofI_ne u

/-- Derivative test. -/
def W14 (g : Hy Fabric) (g₀ : Fabric) : Prop :=
  ∀ K, IsCompact K → K ⊆ wardRegion →
    Near (𝓝 0) (∫ x in K, ‖fderiv ℝ g x - fderiv ℝ g₀ x‖ ^ 4)

open MeasureTheory in
private lemma integral_four_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Hy (V 4 → E)} {g₀ : V 4 → E}
    {K : Set (V 4)} (hK : IsCompact K) (h : TendsCOn 0 uf @g g₀ K) :
    Near (𝓝 0) (∫ x in K, ‖g x - g₀ x‖ ^ 4) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (volume.real K + 1)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hlt : c * volume.real K < ε := by
    rw [show ε = c * (volume.real K + 1) from
      (div_mul_cancel₀ ε (by positivity)).symm]
    gcongr
    exact lt_add_one _
  have he : Ev (∀ x ∈ K, ‖‖g x - g₀ x‖ ^ 4‖ ≤ c) := by
    apply hK.eventually_forall_within
    intro x hx
    apply Eventually.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    have d := h x hx
    exact (((d.tendsto.sub (d.contDiffAt.continuousAt.tendsto.comp tendsto_snd)).norm.pow 4).norm)
      (ge_mem_nhds (by simpa using hc))
  filter_upwards [he] with i hi
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hi) hlt

lemma W14.of_tends {g : Hy Fabric} {g₀ : Fabric}
    (h : TendsCOn 1 uf @g g₀ wardRegion) :
    W14 g g₀ := by
  intro K hK hsub
  exact integral_four_near hK (fun x hx => (h x (hsub hx)).fderiv_right (m := 0) (by decide))

end Cal

end

section
namespace Cyl
open SmoothBranching SmoothBranching.Cyl

open _root_.Set SmoothBranching.Ultra
open scoped Topology

/-- Shift an internal time back near an ordinary representative. -/
public lemma near_shift {p : ℕ} (hp : 0 < p) (t : Hy ℝ) :
    ∃ (m : Hy ℤ) (s : ℝ), Near (𝓝 s) (t - shift (m * p)) := by
  have hp' := shift_pos (by exact_mod_cast hp : (0:ℤ) < p)
  have : Ev (∃ m : ℤ, t - shift (m * p) ∈ Icc 0 (0 + shift p)) :=
    .of_forall (by
      intro i
      obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico hp' t 0).exists
      exact ⟨m, by rw [shift_mul, ← zsmul_eq_mul]; exact Ico_subset_Icc_self hm⟩)
  obtain ⟨m, hm⟩ := ev_exists.mp this
  obtain ⟨s, -, ns⟩ := isCompact_Icc.exists_near hm
  exact ⟨m, s, ns⟩

public lemma near_shift_one (t : Hy ℝ) :
    ∃ (m : Hy ℤ) (s : ℝ), Near (𝓝 s) (t - shift m) := by
  simpa using near_shift (p := 1) (by decide) t

end Cyl
end

/-!
## Witnesses in chamber coordinates

A criterion for `PrismWard` using stationary-center witness balls in
translated coordinates (with a physical dilation). Used both to
transfer `PrismWard` for fixed-period perturbations, by removing an
integer number of periods, and to establish it in the first place
for a long-period vacuum, using witnesses at arbitrary scales.
-/

namespace Cal.PrismWard
open scoped Extensions.Matrix
open SmoothBranching

open Branching.Cyl SmoothBranching.Cyl SmoothBranching.PRS SmoothBranching.Ultra SmoothBranching.Coord Metric _root_.Set _root_.Filter Real
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

private def tensor (b : Bool) (g : Fabric) :=
  pullback (into b) (met g)

variable {b : Bool} {g : Fabric}

private lemma tensor_eq : tensor b g = pullback ofI (met (face b g)) := by
  funext z
  unfold tensor pullback
  rw [jac_into, pull_mul, PRS.met_face b g (ofI_ne z)]
  rfl

private lemma regular {k : ℕ} (hg : Ward.Sound k g) (z) :
    IsMetricAt k (tensor b g) z :=
  (hg.metric (into_ne b z)).pullback
    ((contDiff_into b).contDiffAt.of_le (by rw [← Nat.cast_add_one]; exact WithTop.coe_le_coe.mpr le_top))
    (jac_into_det b z)

private lemma translated (b : Bool) (g : Fabric) (a : ℝ) :
    tensor b (g ∘ (exp (-a) • ·)) =
      (exp (-a)^2)⁻¹ • pullback (· + tx a 0) (tensor b g) := by
  have id : into b ∘ (· + tx a 0) = (exp (-a) • ·) ∘ into b :=
    funext fun _ => into_shift ..
  funext z
  unfold tensor
  rw [Pi.smul_apply, ← pullback_comp (f := (· + tx a 0)) (diff_into ..)
    (differentiableAt_id.add_const _), id,
    pullback_comp (by fun_prop) (diff_into ..), Ward.pullback_scale]
  simp only [pullback, Pi.smul_apply, smul_pull]
  rw [inv_smul_smul₀ (by positivity)]
  rfl

private theorem criterion [KillingAPI] {v : Hy Fabric}
    (hv : Ev (Ward.Sound 2 v))
    (h : ∀ (b : Bool) (t : Hy ℝ) (x : V 3), rad x = 0.099 →
      ∃ (a : Hy ℝ) (s : ℝ), Near (𝓝 s) (t-a) ∧ ∃ r ∈ Ioo (0:ℝ) 0.00001,
        Ev (NoHomothety (tensor b (v ∘ (exp (-a) • ·))) (ball (tx s x) r))) :
    Ev (PrismWard v) := by
  have hc : IsCompact {x : V 3 | rad x = 0.099} := isCompact_rad_eq _
  unfold PrismWard
  apply eventually_all.mpr
  intro b
  refine ev_forall.mpr fun t => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨x, hx, nx⟩ := hc.exists_near hy
  obtain ⟨a, s, ns, r, hr, witness⟩ := h b t x hx
  have n : Near (𝓝 (tx s x)) (tx (t-a) y) :=
    (continuous_fst.tx continuous_snd).continuousAt.tendsto.comp
      (ns.tendsto.prodMk_nhds nx.tendsto)
  have sub : Ev (r + dist (tx s x) (tx (t-a) y) ≤ 0.00001) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.dist n.tendsto)).eventually
      (ge_mem_nhds (by simpa using hr.2))
  filter_upwards [hv, witness, sub] with _ hv witness sub
  rw [← tensor_eq]
  refine witness.transfer isOpen_ball ⟨_, mem_ball_self hr.1⟩ isOpen_ball
    (convex_ball _ _).isPreconnected (fun z _ => regular (k := 2) hv z)
    (· + tx a 0) ?_ (fun _ _ => contDiffAt_id.add contDiffAt_const) ?_
    (b := (exp (-a)^2)⁻¹) (by positivity) (fun z _ => congrFun (translated ..) z)
  · intro z hz
    have e : tx t y = tx (t-a) y + tx a 0 := by rw [← tx_add, add_zero, sub_add_cancel]
    rw [mem_ball, e, dist_add_right]
    exact ball_subset_ball' sub hz
  · intro z _
    have e : jacmat (· + tx a 0) z = 1 := by
      simpa [jacmat, pd, fderiv_add_const] using (jacmat_id (z := z))
    rw [e, Matrix.det_one]
    exact one_ne_zero

private lemma ball_rad {z y : V 4} (hz : z ∈ closedBall y 0.00001) :
    |rad (sp z) - rad (sp y)| ≤ 0.00002 := by
  refine (abs_rad_sub_rad_le _ _).trans ((rad_le _).trans ?_)
  rw [← sp_sub]
  have h : ‖sp (z - y)‖ ≤ 0.00001 := (norm_sp_le _).trans (by rwa [← dist_eq_norm])
  exact (mul_le_mul (show √(3:ℕ) ≤ 2 from by rw [Real.sqrt_le_iff]; norm_num) h
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

/-- Creation. It suffices to have witnesses in arbitrarily small Cartesian balls
about fixed centers, at every scale (zoom first, then use the same centers). -/
public theorem create [KillingAPI] {v : Hy Fabric} (hv : Ev (Good v ∧ IsCd 2 v))
    (bright : ∀ (a : Hy ℝ) (b : Bool) (x : V 3), rad x = 0.099 →
      ∀ r, 0 < r → closedBall (into b (tx 0 x)) r ⊆ X →
        Ev (NoHomothety (met (v ∘ (exp a • ·))) (ball (into b (tx 0 x)) r))) :
    Ev (PrismWard v) := by
  have sv : Ev (Ward.Sound 2 v) := hv.mono fun h => ⟨h.1, fun _ hx => h.2.contDiffAt hx⟩
  refine criterion sv ?_
  intro b t x hx
  let z := tx 0 x
  let U := ball z 0.000005
  refine ⟨t, 0, by simpa using (Near.const (0:ℝ)), 0.000005, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hn : (port b ∩ (outof b ⁻¹' U)) ∈ 𝓝 (into b z) := by
    have hm := into_mem b z
    refine inter_mem ((isOpen_port _).mem_nhds hm)
      ((contDiffAt_outof hm).continuousAt (isOpen_ball.mem_nhds ?_))
    rw [outof_into]
    exact mem_ball_self (by norm_num)
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp hn
  filter_upwards [sv, bright (-t) b x hx r hr (fun _ h => port_subset _ (hs h).1)]
    with _ sv no
  have sub := ball_subset_closedBall.trans hs
  have cd {y} (h : y ∈ ball (into b z) r) := contDiffAt_outof (sub h).1
  refine no.transfer isOpen_ball ⟨_, mem_ball_self hr⟩ isOpen_ball (convex_ball _ _).isPreconnected
    (fun y _ => regular (k := 2) (sv.scale (exp_pos _)) y)
    (outof b) (fun _ h => (sub h).2)
    (fun _ h => (cd h).of_le (by decide)) ?_ one_ne_zero ?_
  · intro y hy
    have id' : outof b ∘ into b = id := funext (outof_into _)
    have he := into_outof (sub hy).1
    have eq := jacmat_comp (g := outof b) (f := into b) (z := outof b y)
      (he.symm ▸ (cd hy).differentiableAt (by decide)) (diff_into ..)
    rw [id', jacmat_id, he] at eq
    exact left_ne_zero_of_mul (by rw [← Matrix.det_mul, ← eq, Matrix.det_one]; exact one_ne_zero)
  · rw [one_smul]
    intro y hy
    have inv : into b ∘ outof b =ᶠ[𝓝 y] id :=
      ((isOpen_port _).eventually_mem (sub hy).1).mono fun _ h => into_outof h
    rw [tensor, ← pullback_comp (diff_into ..) ((cd hy).differentiableAt (by decide)),
      (pullback_congr inv _).eq_of_nhds, pullback_id]

/-!
## Ward transfer

Pull `W14` into chamber coordinates, use local W^{1,4} robustness
on a slightly smaller ball and enlarge (propagation). Reduce to
compact families of centers by the echo law.
-/

open MeasureTheory

section change
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma pow_mix {u v a b z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (h : z ≤ a*u + b*v) :
    z^4 ≤ (a+b)^4 * (u^4 + v^4) := by
  have hz' : z ≤ (a+b) * max u v := by
    rw [add_mul]
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  refine (pow_le_pow_left₀ hz hz' 4).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total v u with hvu|huv
  · rw [max_eq_left hvu]; exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right huv]; exact le_add_of_nonneg_left (by positivity)

private def read (A : V 4 → E →L[ℝ] F) (φ : V 4 → V 4) (g : V 4 → E) (x : V 4) : F :=
  A x (g (φ x))

variable {A : V 4 → E →L[ℝ] F} {φ : V 4 → V 4} {K : Set (V 4)}
  (ha : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 φ)

include ha hp

private lemma cd {g : V 4 → E} (x : V 4) (hx : ContDiffAt ℝ 1 g (φ x)) :
    ContDiffAt ℝ 1 (read A φ g) x :=
  ha.contDiffAt.clm_apply (hx.comp x hp.contDiffAt)

private lemma derivative {x : V 4} {g h : V 4 → E}
    (hg : ContDiffAt ℝ 1 g (φ x)) (hh : ContDiffAt ℝ 1 h (φ x)) :
    ‖fderiv ℝ (read A φ g) x - fderiv ℝ (read A φ h) x‖^4 ≤
      (‖A x‖ * ‖fderiv ℝ φ x‖ + ‖fderiv ℝ A x‖)^4 *
        (‖fderiv ℝ g (φ x) - fderiv ℝ h (φ x)‖^4 + ‖g (φ x) - h (φ x)‖^4) := by
  have eq : read A φ g - read A φ h = fun y => A y (((g-h) ∘ φ) y) :=
    funext fun y => (map_sub (A y) _ _).symm
  have d : DifferentiableAt ℝ (g-h) (φ x) := (hg.sub hh).differentiableAt one_ne_zero
  have dp := hp.differentiable one_ne_zero x
  rw [← fderiv_sub ((cd ha hp _ hg).differentiableAt one_ne_zero)
    ((cd ha hp _ hh).differentiableAt one_ne_zero),
    ← fderiv_sub (hg.differentiableAt one_ne_zero) (hh.differentiableAt one_ne_zero),
    eq, fderiv_clm_apply (ha.differentiable one_ne_zero x) (d.comp x dp), fderiv_comp x d dp]
  refine pow_mix (by positivity) (norm_nonneg _) (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [mul_assoc, mul_comm ‖fderiv ℝ φ x‖]
    exact ((A x).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  · rw [← ContinuousLinearMap.opNorm_flip (fderiv ℝ A x)]
    exact ContinuousLinearMap.le_opNorm _ _

private lemma integral_est (hK : IsCompact K)
    (hi : Function.Injective φ) (hd : ∀ x, (fderiv ℝ φ x).det ≠ 0) :
    ∃ C : ℝ, ∀ (g h : V 4 → E), (∀ x ∈ φ '' K, ContDiffAt ℝ 1 g x) →
      (∀ x ∈ φ '' K, ContDiffAt ℝ 1 h x) →
        (∫ x in K, ‖fderiv ℝ (read A φ g) x - fderiv ℝ (read A φ h) x‖^4) ≤
          C * ((∫ x in φ '' K, ‖fderiv ℝ g x - fderiv ℝ h x‖^4) +
            ∫ x in φ '' K, ‖g x - h x‖^4) := by
  have cf := hp.continuous_fderiv one_ne_zero
  have cj := (ContinuousLinearMap.continuous_det.comp cf).abs
  have smooth : Continuous fun x =>
      (‖A x‖ * ‖fderiv ℝ φ x‖ + ‖fderiv ℝ A x‖)^4 / |(fderiv ℝ φ x).det| :=
    (((ha.continuous.norm.mul cf.norm).add
      (ha.continuous_fderiv one_ne_zero).norm).pow 4).div cj (fun x => abs_ne_zero.mpr (hd _))
  obtain ⟨C, hC⟩ := hK.bddAbove_image smooth.continuousOn
  refine ⟨C, ?_⟩
  intro g h hg hh
  have c₀ : ContinuousOn (fun y => ‖g y - h y‖^4) (φ '' K) := fun y hy =>
    (((hg y hy).continuousAt.sub (hh y hy).continuousAt).norm.pow 4).continuousWithinAt
  have c₁ : ContinuousOn (fun y => ‖fderiv ℝ g y - fderiv ℝ h y‖^4) (φ '' K) :=
    fun y hy => ((((hg y hy).continuousAt_fderiv one_ne_zero).sub
      ((hh y hy).continuousAt_fderiv one_ne_zero)).norm.pow 4).continuousWithinAt
  have hK' := hK.image hp.continuous
  rw [← integral_add (c₁.integrableOn_compact hK') (c₀.integrableOn_compact hK'),
    integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
      (fun x _ => (hp.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) hi.injOn,
    ← integral_const_mul]
  apply setIntegral_mono_on _ _ hK.measurableSet
  · intro x hx
    rw [smul_eq_mul, ← mul_assoc]
    exact (derivative ha hp (hg _ ⟨x, hx, rfl⟩) (hh _ ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (abs_pos.mpr (hd x))).mp (hC ⟨x, hx, rfl⟩)) (by positivity))
  · refine ContinuousOn.integrableOn_compact hK (fun x hx => ?_)
    have hy := mem_image_of_mem φ hx
    exact ((((cd ha hp _ (hg _ hy)).continuousAt_fderiv one_ne_zero).sub
      ((cd ha hp _ (hh _ hy)).continuousAt_fderiv one_ne_zero)).norm.pow 4).continuousWithinAt
  · exact ((cj.continuousOn.smul ((c₁.add c₀).comp hp.continuous.continuousOn
      (mapsTo_image φ K))).const_mul C).integrableOn_compact hK

end change

private def A (b : Bool) (x : V 4) : EAlg.Ten ℝ →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun u := pull (EAlg.mat u) (jacmat (into b) x)
    map_add' u v := by rw [map_add, add_pull]
    map_smul' c u := by rw [map_smul, smul_pull]; rfl }

private lemma A_cd (b : Bool) : ContDiff ℝ 1 (A b) :=
  contDiff_clm_apply_iff.mpr fun u =>
    contDiff_iff_contDiffAt.mpr fun _ =>
      (contDiffAt_const (c := EAlg.mat u)).pull ((contDiff_into b).contDiffAt.jacmat (by decide))

private lemma jac_det (b : Bool) (x : V 4) : (fderiv ℝ (into b) x).det ≠ 0 := by
  have h := jac_into_det b x
  rw [← LinearMap.det_toLin'] at h
  rw [← matCL_jacmat]
  exact h

private lemma robust [RobustAPI] {g : Fabric} {v : Hy Fabric} {b : Bool}
    {z : V 4} {r : ℝ}
    (hg : Ward.Sound 50 g) (hv : Ev (Ward.Sound 2 v))
    (tc : TendsCOn 0 uf @v g X) (w : W14 v g)
    (hr : 0 < r)
    (sub : into b '' closedBall z r ⊆ wardRegion)
    (no : NoHomothety (tensor b g) (ball z r)) :
    Ev (NoHomothety (tensor b v) (ball z r)) := by
  have hK := isCompact_closedBall z r
  obtain ⟨ε, hε, ok⟩ := RobustAPI.local_ball no hr (fun z _ => regular (k := 50) hg z)
  have ct : TendsCOn 0 uf (fun _ => tensor b v) (tensor b g) (closedBall z r) :=
    fun x _ => (((A_cd b).contDiffAt.of_le (by decide)).tendsCAt).clm_apply
      ((((contDiff_into b).contDiffAt.of_le (by decide)).tendsCAt).andThen
        (tc _ (into_ne b x)))
  have hK' := hK.image (contDiff_into b).continuous
  have hx := sub.trans wardRegion_subset
  obtain ⟨C, hC⟩ := integral_est (A_cd b) ((contDiff_into b).of_le (by decide))
    hK (into_injective b) (jac_det b)
  have d := w _ hK' sub
  have e := integral_four_near hK' (tc.mono hx)
  filter_upwards [hv, Metric.tendstoUniformlyOn_iff.mp (ct.tendstoUniformlyOn hK) ε hε,
    ((d.tendsto.add e.tendsto).const_mul C).eventually (ge_mem_nhds (by simpa using hε))]
    with _ hv hc hi
  refine ok _ (fun z _ => regular (k := 2) hv z) ?_ ?_
  · intro z hz
    rw [← dist_eq_norm, dist_comm]
    exact (hc z hz).le
  · exact (hC v g (fun x h => (hv.cd x (hx h)).of_le (by decide))
      (fun x h => (hg.cd x (hx h)).of_le (by decide))).trans hi

open SmoothBranching.PRS.Mirror in
private lemma subregion {y : V 3} (hy : rad y = 0.099) (b : Bool) (s : ℝ) :
    into b '' closedBall (tx s y) 0.00001 ⊆ wardRegion := by
  rintro _ ⟨z, hz, rfl⟩ c
  obtain ⟨hl, hu⟩ : 0.098 < rad (sp z) ∧ rad (sp z) < 0.211 := by
    have h := ball_rad hz
    rw [sp_tx, abs_le, le_sub_iff_add_le, sub_le_iff_le_add] at h
    rw [hy] at h
    exact ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
  have hp := lt_trans (by norm_num : (0:ℝ) < 0.098) hl
  rcases (show c = b ∨ c = !b by cases b <;> cases c <;> simp) with rfl | rfl
  · exact ⟨z, hl, rfl⟩
  · have hne := rad_pos_iff.mp hp
    refine ⟨across z, ?_, into_other b hne⟩
    rw [mem_ofPred_eq, rad_across hne]
    exact (lt_trans (by norm_num) dual_rear).trans
      (dual_anti hp (mem_Ioi.mpr (by norm_num)) hu)

/-- Preservation at a fixed period under weak comparison of the derivative
and mere uniform-on-compacts comparison of the metric. -/
public theorem transfer [RobustAPI] [KillingAPI] {p : ℕ} {g : Fabric} {v : Hy Fabric}
    (w : PrismWard g) (hg : Good g) (cg : IsCd 50 g) (hp : 0 < p)
    (tc : TendsCOn 0 uf @v g X) (dh : W14 v g) :
    Ev (Good v → IsCd 2 v → Echo p v → PrismWard v) := by
  refine ev_imp.mpr fun gv => ev_imp.mpr fun cv => ev_imp.mpr fun he => ?_
  have sg : Ward.Sound 50 g := ⟨hg, fun _ hx => cg.contDiffAt hx⟩
  have sv : Ev (Ward.Sound 2 v) :=
    (gv.and cv).mono fun h => ⟨h.1, fun _ hx => h.2.contDiffAt hx⟩
  refine criterion sv ?_
  intro b t x hx
  obtain ⟨m, s, ns⟩ := near_shift hp t
  refine ⟨shift (m * p), s, ns, ?_⟩
  have nr : NoHomothety (tensor b g) (ball (tx s x) 0.00001) := tensor_eq.symm ▸ w b s x hx
  obtain ⟨r, hr, nr⟩ := nr.inset_ball (by norm_num) (fun _ _ =>
    regular (k := 2) (sg.of_le (by decide)) _)
  refine ⟨r, hr, ?_⟩
  have step := robust sg sv tc dh hr.1
    ((image_mono (closedBall_subset_closedBall hr.2.le)).trans (subregion hx b s)) nr
  filter_upwards [step, he] with _ nok he
  rw [← shift_neg, exp_shift, ← neg_mul,
    show v ∘ ((2:ℝ) ^ (-m * (p : ℤ)) • ·) = v from funext (he.int_mul (-m))]
  exact nok

end Cal.PrismWard

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
