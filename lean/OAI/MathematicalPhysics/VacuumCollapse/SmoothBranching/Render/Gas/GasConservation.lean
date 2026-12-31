module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Conservation of brightness stress

The sliced Hamilton field preserves volume in position-momentum space.
Testing the Liouville equation against a wave covector component therefore
gives the mixed-index density divergence identity. Terms arising when
the momentum derivative falls on the cutoff have zero radial integral,
by the homogeneity. This proves conservation as used in V.C1 and the
rendering argument.

Main results:
* `dvg_density` (physical form)
* `divert_stress` (normalized form)

We also record smoothness in parameters.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar MeasureTheory

/-! ## Momentum integrations with support on a shell -/

def momentumShell : Set (V 3) := rad ⁻¹' Icc (1/2) (3/2)

theorem compact_shell : IsCompact momentumShell :=
  (isCompact_closedBall 0 (3/2)).of_isClosed_subset (isClosed_Icc.preimage continuous_rad) <|
    fun p hp => Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans
      ((norm_le_rad p).trans hp.2))

theorem ne_shell {p} (hp : p ∈ momentumShell) : p ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp.1)

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} {x : E}

structure InShell (n : ℕ∞ω) (f : E → V 3 → F) (x : E) : Prop where
  out : ∀ y p, p ∉ momentumShell → f y p = 0
  smooth : ∀ p, p ≠ 0 → ContDiffAt ℝ n (Function.uncurry f) (x, p)

namespace InShell

variable {f : E → V 3 → F} (h : InShell n f x)
include h

theorem out_near {p} (hp : p ∉ momentumShell) (y : E) :
    Function.uncurry f =ᶠ[𝓝 (y, p)] fun _ => (0 : F) :=
  ((continuousAt_snd (p := (y, p))).eventually (compact_shell.isClosed.isOpen_compl.eventually_mem hp)).mono
    fun _ hz => h.out _ _ hz

theorem cd (p : V 3) : ContDiffAt ℝ n (Function.uncurry f) (x, p) := by
  by_cases hp : p ∈ momentumShell
  · exact h.smooth p (ne_shell hp)
  · exact contDiffAt_const.congr_of_eventuallyEq (h.out_near hp x)

theorem eventually (hn : n ≠ ∞) : ∀ᶠ y in 𝓝 x, InShell n f y := by
  have he : ∀ᶠ y in 𝓝 x, ∀ p ∈ momentumShell, ContDiffAt ℝ n (Function.uncurry f) (y, p) :=
    compact_shell.eventually_forall_of_forall_eventually fun p _ => (h.cd p).eventually hn
  refine he.mono fun y hy => ⟨h.out, fun p _ => ?_⟩
  by_cases hp : p ∈ momentumShell
  · exact hy p hp
  · exact contDiffAt_const.congr_of_eventuallyEq (h.out_near hp y)

theorem left (p : V 3) : ContDiffAt ℝ n (fun y => f y p) x :=
  ((h.cd p).comp x (contDiffAt_id.prodMk contDiffAt_const) :)

theorem right : ContDiff ℝ n (f x) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    ((h.cd p).comp p (contDiffAt_const.prodMk contDiffAt_id) :)

theorem compact (y : E) : HasCompactSupport (f y) :=
  HasCompactSupport.of_support_subset_isCompact compact_shell <| fun p hp =>
    not_not.mp fun hn => hp (h.out y p hn)

theorem integrable : Integrable (f x) :=
  h.right.continuous.integrable_of_hasCompactSupport (h.compact x)

theorem restrict (y : E) :
    ∫ p in momentumShell, f y p = ∫ p, f y p :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (h.out y)

theorem cd_integral (hn : n ≤ ∞) :
    ContDiffAt ℝ n (fun y => ∫ p, f y p) x := by
  simp_rw [← h.restrict]
  exact contDiffAt_setIntegral_compact compact_shell (fun p _ => h.cd p)
    (hn.trans_lt (by simp)).ne

theorem fderiv_left {m : ℕ∞ω} (hm : m+1 ≤ n) :
    InShell m (fun y p => fderiv ℝ (fun z => f z p) y) x where
  out _ _ hp := by simp_rw [fun y => h.out y _ hp]; rw [fderiv_const_apply]
  smooth p _ :=
    ContDiffAt.fderiv (f := fun a : E × V 3 => fun z => f z a.2)
      ((h.cd p).comp ((x, p), x) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst hm

theorem fderiv_right {m : ℕ∞ω} (hm : m+1 ≤ n) :
    InShell m (fun y p => fderiv ℝ (f y) p) x where
  out y _ hp := by
    have he : f y =ᶠ[𝓝 _] fun _ => (0 : F) :=
      (compact_shell.isClosed.isOpen_compl.eventually_mem hp).mono fun p => h.out y p
    rw [he.fderiv_eq]
    rw [fderiv_const_apply]
  smooth p _ :=
    ContDiffAt.fderiv (f := fun a : E × V 3 => f a.1)
      ((h.cd p).comp ((x, p), p) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd hm

theorem smul {a : E → V 3 → ℝ}
    (ha : ∀ p, p ≠ 0 → ContDiffAt ℝ n (Function.uncurry a) (x, p)) :
    InShell n (fun y p => a y p • f y p) x where
  out y p hp := by rw [h.out y p hp, smul_zero]
  smooth p hp := (ha p hp).smul (h.cd p)

omit h

theorem hasFDerivAt_integral (h : InShell 1 f x) :
    HasFDerivAt (fun y => ∫ p, f y p)
      (∫ p, fderiv ℝ (fun z => f z p) x) x := by
  simp_rw [← h.restrict, ← (h.fderiv_left (m := 0) (by simp)).restrict]
  exact hasFDerivAt_setIntegral_compact compact_shell fun p _ => h.cd p

theorem fderiv_integral [CompleteSpace F] (h : InShell 1 f x) (v : E) :
    fderiv ℝ (fun y => ∫ p, f y p) x v = ∫ p, fderiv ℝ (fun z => f z p) x v := by
  rw [h.hasFDerivAt_integral.fderiv]
  exact ContinuousLinearMap.integral_apply (h.fderiv_left (m := 0) (by simp)).integrable v

theorem integrable_pd_left {d : ℕ} {x : V d} {f : V d → V 3 → F}
    (h : InShell 1 f x) (i) :
    Integrable (fun p => pd i (fun y => f y p) x) :=
  (h.fderiv_left (m := 0) (by simp)).integrable.apply_continuousLinearMap _

theorem integrable_pd_right (h : InShell 1 f x) (i) :
    Integrable (fun p => pd i (f x) p) :=
  (h.fderiv_right (m := 0) (by simp)).integrable.apply_continuousLinearMap _

theorem integral_pd {f : E → V 3 → ℝ} (h : InShell 1 f x) (i) :
    ∫ p, pd i (f x) p = 0 := by
  have hi : Integrable (fun p => 1 * fderiv ℝ (f x) p (Pi.single i 1)) := by
    simp only [one_mul]
    exact h.integrable_pd_right i
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ => 1) (by simp) hi
    (by simpa only [one_mul] using h.integrable)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => (h.right.contDiffAt).differentiableAt_one)
  simpa [pd] using he

end InShell

/-! ## Smoothness -/

private theorem small_band {r : ℝ} (hr : r ∈ Ioo (3/4) (5/4)) :
    r ∈ Icc (1/2) (3/2) :=
  Ioo_subset_Icc_self ((Ioo_subset_Ioo (by norm_num) (by norm_num)) hr)

variable {g : E → Mat 4 4} {B : E → V 3 → ℝ}
    (hg : ContDiffAt ℝ n g x) (hs : Sliced (g x))
    (hB : ∀ p, p ≠ 0 → ContDiffAt ℝ n (Function.uncurry B) (x, p))
    (hn : n ≤ ∞)

include hg hs hB hn

theorem density_shell : InShell n (fun y p => B y p • densityKernel (g y) p) x where
  smooth p hp := (hB p hp).smul (cd_densityKernel
    (hg.comp (f := Prod.fst) (x, p) contDiffAt_fst) contDiffAt_snd hs hn)
  out y p hp := by
    have : densityKernel (g y) p = 0 :=
      not_ne_iff.mp fun he => hp (small_band (densityKernel_support he))
    rw [this, smul_zero]

theorem cd_density : ContDiffAt ℝ n (fun y => density (g y) (B y)) x :=
  (density_shell hg hs hB hn).cd_integral hn

theorem stress_shell : InShell n (fun y p => B y p • kernel (g y) p) x where
  smooth p hp := (hB p hp).smul (cd_kernel
    (hg.comp (f := Prod.fst) (x, p) contDiffAt_fst) contDiffAt_snd hs hn)
  out y p hp := by
    have : kernel (g y) p = 0 :=
      not_ne_iff.mp fun he => hp (Ioo_subset_Icc_self (kernel_support he))
    rw [this, smul_zero]

theorem cd_stress : ContDiffAt ℝ n (fun y => stress (g y) (B y)) x :=
  (stress_shell hg hs hB hn).cd_integral hn

theorem tensor_shell : InShell n (fun y p => B y p • tensorKernel (g y) p) x where
  smooth p hp := (hB p hp).smul (cd_tensorKernel
    (hg.comp (f := Prod.fst) (x, p) contDiffAt_fst) contDiffAt_snd hs hn)
  out y p hp := by
    have : tensorKernel (g y) p = 0 :=
      not_ne_iff.mp fun he => hp (small_band (tensorKernel_support he))
    rw [this, smul_zero]

theorem cd_tensor : ContDiffAt ℝ n (fun y => tensor (g y) (B y)) x :=
  (tensor_shell hg hs hB hn).cd_integral hn

omit hg hs hB hn in
theorem cd_stressTen {G : E → EAlg.Ten ℝ} (hg : ContDiffAt ℝ n G x)
    (hs : Sliced (EAlg.mat (G x)))
    (hB : ∀ p, p ≠ 0 → ContDiffAt ℝ n (Function.uncurry B) (x, p)) (hn : n ≤ ∞) :
    ContDiffAt ℝ n (fun y => stressTen (G y) (B y)) x := by
  simp_rw [stressTen_eq]
  exact EAlg.dualTen.contDiff.comp_contDiffAt x
    (cd_stress (EAlg.mat.contDiff.comp_contDiffAt x hg) hs hB hn)

end

/-! ## Divergence of the Hamilton field -/

private theorem sliceLeft {E D F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × D → F} {x : E} {p : D}
    (h : DifferentiableAt ℝ f (x, p)) (u) :
    fderiv ℝ (fun y => f (y, p)) x u = fderiv ℝ f (x, p) (u, 0) :=
  DFunLike.congr_fun (fderiv_slice1 h) u

private theorem sliceRight {E D F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × D → F} {x : E} {p : D}
    (h : DifferentiableAt ℝ f (x, p)) (u) :
    fderiv ℝ (fun q => f (x, q)) p u = fderiv ℝ f (x, p) (0, u) :=
  DFunLike.congr_fun (fderiv_slice2 h) u

variable {g : Met} {x : V 4} {p : V 3}

private def H (g : Met) (z : V 4 × V 3) : ℝ := ham (g z.1) z.2

section

variable (hg : Regular g x) (hp : p ≠ 0)
include hg hp

private theorem cdH : ContDiffAt ℝ 2 (H g) (x, p) :=
  ((cd_ham hg.sliced hp).comp (x, p)
    ((hg.cd.comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd) :)

private theorem cddH : ContDiffAt ℝ 1 (fderiv ℝ (H g)) (x, p) :=
  (cdH hg hp).fderiv_right (by norm_num)

private theorem dH_left (i : Fin 3) :
    force g x p i = -(fderiv ℝ (H g) (x, p) (Pi.single i.succ 1, 0)) := by
  rw [← sliceLeft ((cdH hg hp).differentiableAt (by decide))]
  rfl

private theorem dH_right (i : Fin 3) :
    tang (g x) p i.succ = fderiv ℝ (H g) (x, p) (0, Pi.single i 1) := by
  rw [← sliceRight ((cdH hg hp).differentiableAt (by decide))]
  change _ = fderiv ℝ (ham (g x)) p _
  rw [fderiv_ham hg.sliced hp]
  simp [tang]

theorem cd_force :
    ContDiffAt ℝ 1 (Function.uncurry (force g)) (x, p) := by
  refine contDiffAt_pi.mpr fun i =>
    (((cddH hg hp).clm_apply (contDiffAt_const (c := (Pi.single i.succ 1, 0)))).neg)
      |>.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hg.eventually,
    continuousAt_snd.eventually (eventually_ne_nhds hp)] with z hz hn
  exact dH_left hz hn i

private theorem divergence_pair (i : Fin 3) :
    pd i.succ (fun y => tang (g y) p i.succ) x +
    pd i (fun q => force g x q i) p = 0 := by
  have ha : (fun y => tang (g y) p i.succ) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (H g) (y, p) (0, Pi.single i 1) :=
    hg.eventually.mono fun _ hy => dH_right hy hp i
  have hb : (fun q => force g x q i) =ᶠ[𝓝 p]
      fun q => -(fderiv ℝ (H g) (x, q) (Pi.single i.succ 1, 0)) :=
    (eventually_ne_nhds hp).mono fun _ hq => dH_left hg hq i
  have dh := (cddH hg hp).differentiableAt_one
  have hl : DifferentiableAt ℝ (fun y => fderiv ℝ (H g) (y, p)) x :=
    dh.comp x (differentiableAt_id.prodMk (differentiableAt_const p))
  have hr : DifferentiableAt ℝ (fun q => fderiv ℝ (H g) (x, q)) p :=
    dh.comp p ((differentiableAt_const x).prodMk differentiableAt_id)
  rw [ha.pd_eq, hb.pd_eq, pd_fun_neg,
    pd_clm_apply hl (differentiableAt_const _), pd_const, map_zero, add_zero,
    pd_clm_apply hr (differentiableAt_const _), pd_const, map_zero, add_zero,
    pd, pd, sliceLeft dh, sliceRight dh, ((cdH hg hp).isSymmSndFDerivAt (by simp)).eq,
    add_neg_cancel]

theorem hamilton_divergence :
    (∑ i, pd i (fun y => tang (g y) p i) x) +
    (∑ j, pd j (fun q => force g x q j) p) = 0 := by
  rw [Fin.sum_univ_succ]
  simp_rw [tang_time, pd_const, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => divergence_pair hg hp i

end

private theorem div_product {d : ℕ}
    {v : V d → V d} {f : V d → ℝ} {y}
    (hv : DifferentiableAt ℝ v y) (hf : DifferentiableAt ℝ f y) :
    (∑ i, pd i (fun z => v z i * f z) y) =
      (∑ i, pd i (fun z => v z i) y) * f y + fderiv ℝ f y (v y) := by
  rw [fderiv_apply_eq_sum_pd, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => pd_fun_mul (differentiableAt_pi.mp hv i) hf

theorem liouville_divergence (hg : Regular g x) (hp : p ≠ 0)
    {f : V 4 → V 3 → ℝ} (hf : DifferentiableAt ℝ (Function.uncurry f) (x, p)) :
    (∑ i, pd i (fun y => tang (g y) p i * f y p) x) +
    (∑ j, pd j (fun q => force g x q j * f x q) p) =
      liouville g f x p := by
  have hv := contDiffAt_tang hg.cd contDiffAt_const hg.sliced hp
  have hw : DifferentiableAt ℝ (force g x) p :=
    (cd_force hg hp).differentiableAt_one.comp p
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hl : DifferentiableAt ℝ (fun y => f y p) x :=
    hf.comp (f := fun y => (y, p)) x (differentiableAt_id.prodMk (differentiableAt_const p))
  have hr : DifferentiableAt ℝ (f x) p :=
    hf.comp p ((differentiableAt_const x).prodMk differentiableAt_id)
  rw [div_product (hv.differentiableAt (by decide)) hl,
    div_product hw hr, add_add_add_comm, ← add_mul, hamilton_divergence hg hp,
    zero_mul, zero_add]
  exact (congrArg₂ (· + ·) (sliceLeft hf _) (sliceRight hf _)).trans (by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, liouville])

/-- The zeroth moment identity for any distribution supported on a shell. -/
theorem continuity_identity {f : V 4 → V 3 → ℝ} (hg : Regular g x)
    (h : InShell 1 f x) :
    Integrable (liouville g f x) ∧
    (∑ i, pd i (fun y => ∫ p, tang (g y) p i * f y p) x) =
      ∫ p, liouville g f x p := by
  have ht (p) (hp : p ≠ 0) :
      ContDiffAt ℝ 1 (fun z => tang (g z.1) z.2) (x, p) :=
    contDiffAt_tang ((hg.cd.of_le (by norm_num)).comp (f := Prod.fst) _ contDiffAt_fst)
      contDiffAt_snd hg.sliced hp
  have hv (i) : InShell 1 (fun y p => tang (g y) p i * f y p) x :=
    h.smul (a := fun y p => tang (g y) p i) fun p hp => contDiffAt_pi.mp (ht p hp) i
  have hw (j) : InShell 1 (fun y p => force g y p j * f y p) x :=
    h.smul (a := fun y p => force g y p j) fun _ hp =>
      contDiffAt_pi.mp (cd_force hg hp) j
  let a (i) (p) := pd i (fun y => tang (g y) p i * f y p) x
  let b (j) (p) := pd j (fun q => force g x q j * f x q) p
  have ha (i) : Integrable (a i) := (hv i).integrable_pd_left i
  have hb (j) : Integrable (b j) := (hw j).integrable_pd_right j
  have ha' : Integrable (fun p => ∑ i, a i p) :=
    integrable_finsetSum _ (fun i _ => ha i)
  have hb' : Integrable (fun p => ∑ j, b j p) :=
    integrable_finsetSum _ (fun j _ => hb j)
  have he : ∀ᵐ p, (∑ i, a i p) + (∑ j, b j p) = liouville g f x p := by
    filter_upwards [show ∀ᵐ p : V 3, p ≠ 0 by simp [ae_iff]] with p hp
    exact liouville_divergence hg hp (h.cd p).differentiableAt_one
  refine ⟨(ha'.add hb').congr he, ?_⟩
  rw [← integral_congr_ae he, integral_add ha' hb',
    integral_finsetSum _ (fun i _ => ha i), integral_finsetSum _ (fun j _ => hb j),
    Finset.sum_eq_zero (f := fun j => ∫ p, b j p) (fun j _ => (hw j).integral_pd j), add_zero]
  exact Finset.sum_congr rfl fun i _ => (hv i).fderiv_integral _

/-! ## Strip off the cutoff in continuity identity -/

def tint (r : ℝ) : ℝ := chi r ^ 2 / mass

theorem tint_cd : ContDiff ℝ 1 tint :=
  ((contDiff_chi.of_le (by simp)).pow 2).div_const _

theorem tint_support {r} (h : tint r ≠ 0) : r ∈ Ioo (3/4) (5/4) :=
  chi_support fun he => h (by simp [tint, he])

theorem tint_integral_deriv :
    ∫ r in Ioi (0 : ℝ), deriv tint r = 0 := by
  by_cases hi : IntegrableOn (deriv tint) (Ioi 0) volume
  · have ht : Tendsto tint atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (5/4:ℝ)] with r hr
      exact (not_ne_iff.mp fun h => (tint_support h).2.not_ge hr).symm
    rw [integral_Ioi_of_hasDerivAt_of_tendsto tint_cd.continuous.continuousWithinAt
      (fun r _ => (tint_cd.contDiffAt (x := r)).differentiableAt_one.hasDerivAt) hi ht]
    simp [tint]
  · exact integral_undef hi

theorem tint_rad_cd : ContDiff ℝ 1 (fun p : V 3 => tint (rad p)) :=
  ((contDiff_chi_rad.of_le (by simp)).pow 2).div_const _

theorem tint_shell {f : V 4 → V 3 → ℝ}
    (hf : ∀ p, p ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry f) (x, p)) :
    InShell 1 (fun y p => tint (rad p) * f y p) x where
  smooth p hp :=
    (tint_rad_cd.comp_contDiffAt (x, p) contDiffAt_snd).mul (hf p hp)
  out y p hp := by
    have : tint (rad p) = 0 :=
      not_ne_iff.mp fun he => hp (small_band (tint_support he))
    rw [this, zero_mul]

theorem liouville_path {f : V 4 → V 3 → ℝ} {X : ℝ → V 4} {P : ℝ → V 3} {t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (X t, P t))
    (hx : HasDerivAt X (tang (g (X t)) (P t)) t)
    (hp : HasDerivAt P (force g (X t) (P t)) t) :
    HasDerivAt (fun s => f (X s) (P s)) (liouville g f (X t) (P t)) t :=
  pathDiff₂ hf hx hp

theorem liouville_mul (g : Met) {f w : V 4 → V 3 → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, p))
    (hw : DifferentiableAt ℝ (Function.uncurry w) (x, p)) :
    liouville g (fun y p => f y p * w y p) x p =
      liouville g f x p * w x p + f x p * liouville g w x p := by
  obtain ⟨X, rfl, hx⟩ := exists_curve x (tang (g x) p)
  obtain ⟨P, rfl, hp⟩ := exists_curve p (force g (X 0) p)
  exact (liouville_path (f := fun y q => f y q * w y q) (hf.mul hw) hx hp).unique
    ((liouville_path hf hx hp).mul (liouville_path hw hx hp))

private theorem diff_tint : DifferentiableAt ℝ
    (Function.uncurry (fun (_ : V 4) p => tint (rad p))) (x, p) :=
  (tint_rad_cd.comp_contDiffAt (x, p) contDiffAt_snd).differentiableAt_one

theorem liouville_tint (g : Met) (x) (hp : p ≠ 0) :
    liouville g (fun _ p => tint (rad p)) x p =
      deriv tint (rad p) * (dir p ⬝ᵥ force g x p) := by
  obtain ⟨X, rfl, hx⟩ := exists_curve x (tang (g x) p)
  obtain ⟨P, rfl, hP⟩ := exists_curve p (force g (X 0) p)
  refine (liouville_path diff_tint hx hP).unique
    (tint_cd.contDiffAt.differentiableAt_one.hasDerivAt.comp 0 ?_)
  rw [← fderiv_rad hp]
  exact pathDiff (contDiffAt_rad hp).differentiableAt_one hP

/-- In the continuity identity with an integrand homogeneous of degree
−3 before multiplying by the cutoff, differentiation of the cutoff
can be dropped from the RHS. -/
theorem weighted_continuity {f : V 4 → V 3 → ℝ} (hg : Regular g x)
    (hf : ∀ p, p ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry f) (x, p))
    (hh : Homo (-3) (f x)) {s : V 3 → ℝ} (hs : Integrable s)
    (he : ∀ p, p ≠ 0 → s p = tint (rad p) * liouville g f x p) :
    (∑ i, pd i (fun y => ∫ p, tang (g y) p i * (tint (rad p) * f y p)) x) =
      ∫ p, s p := by
  let c := liouville g (fun y p => tint (rad p) * f y p) x
  obtain ⟨hi, h⟩ := continuity_identity hg (tint_shell hf)
  have hc (q) (hq : q ≠ 0) :
      c q - s q = deriv tint (rad q) * (dir q ⬝ᵥ force g x q) * f x q := by
    rw [he q hq]
    dsimp [c]
    rw [liouville_mul g diff_tint (hf q hq).differentiableAt_one, liouville_tint g x hq,
      add_sub_cancel_right]
  rw [h, ← sub_eq_zero, ← integral_sub hi hs]
  refine (integral_of_radial_eq (f := fun q => c q - s q) (g := fun _ => (0:ℝ))
    (hi.sub hs) (integrable_zero ..) ?_).trans (by simp)
  intro p hp
  simp only [smul_eq_mul, mul_zero, integral_zero]
  calc
    _ = ∫ t in Ioi (0 : ℝ), deriv tint (t * rad p) * ((dir p ⬝ᵥ force g x p) * f x p) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      rw [hc _ (smul_ne_zero ht.ne' hp), rad_smul, abs_of_pos ht, dir_smul ht,
        force_smul _ _ _ ht.le, dotProduct_smul, smul_eq_mul, hh ht hp]
      norm_num
      field_simp
    _ = 0 := by rw [integral_mul_const, integral_comp_mul_right_Ioi _ _ (rad_pos_iff.mpr hp),
      zero_mul, tint_integral_deriv, smul_zero, zero_mul]

/-! ## Mixed-index identity -/

open EAlg WJ

theorem lower_density_div {G t : V 4 → Ten ℝ}
    (hG : DifferentiableAt ℝ G x) (hd : (mat (G x)).det ≠ 0)
    (ht : DifferentiableAt ℝ t x) (i : Fin 4) :
    (mat (G x) *ᵥ dvg (j1 G x) (j1 t x)) i =
      (∑ a, pd a (fun y => (dualMat (t y) * mat (G y)) a i) x) -
        (t x ⬝ᵥ pd i G x) / 2 := by
  have hm : DifferentiableAt ℝ (fun y => mat (G y)) x :=
    mat.differentiableAt.comp x hG
  have hn : DifferentiableAt ℝ (fun y => dualMat (t y)) x :=
    dualMat.differentiableAt.comp x ht
  refine (lower_dvg (g := j1 G x) hd _ _).trans
    (congrArg₂ (· - ·) (Finset.sum_congr rfl fun a _ => ?_) rfl)
  rw [pd_matrix_elem (hn.matrix_mul hm), pd_matrix_mul hn hm, pd_clm_comp _ ht,
    pd_clm_comp _ hG, Matrix.add_apply, mul_apply, mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mat_apply, mat_apply, ix_swap i b]
  rfl

theorem dualTen_dyad (u v : V 4) (z : Ten ℝ) :
    dualTen (vecMulVec u v) ⬝ᵥ z = bil (mat z) u v := by
  rw [dualTen_dot, bil, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_apply, mat_apply, _root_.mul_assoc, _root_.mul_comm (v j)]

theorem densityKernel_dot (G : Mat 4 4) (p) (z : Ten ℝ) :
    dualTen (densityKernel G p) ⬝ᵥ z =
      2 * tint (rad p) * hamVar G p (mat z) := by
  rw [densityKernel, bare, map_smul, map_smul, smul_dotProduct, smul_dotProduct,
    dualTen_dyad, smul_eq_mul, smul_eq_mul, tint, hamVar]
  rarith

theorem bare_mixed {G : Mat 4 4} (hs : Sliced G) (hp : p ≠ 0) :
    bare G p * G = -(vecMulVec (tang G p) (wav G p)) := by
  rw [bare, Matrix.smul_mul, vecMulVec_mul, ← mulVec_transpose, hs.isSymm.eq,
    lower_tang hs hp, vecMulVec_smul, neg_smul]

theorem density_mixed {G : Mat 4 4} {B : V 3 → ℝ} (hs : Sliced G)
    (hi : Integrable (fun p => B p • densityKernel G p)) (a i : Fin 4) :
    (density G B * G) a i =
      ∫ p, tang G p a * (tint (rad p) * (B p * -wav G p i)) := by
  let L : Mat 4 4 →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M * G) a i
      map_add' := fun _ _ => by rw [Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun _ _ => by rw [Matrix.smul_mul]; rfl }
  refine (L.toContinuousLinearMap.integral_comp_comm hi).symm.trans (integral_congr_ae ?_)
  filter_upwards [show ∀ᵐ p : V 3, p ≠ 0 by simp [ae_iff]] with p hp
  change ((B p • densityKernel G p) * G) a i = _
  rw [densityKernel, Matrix.smul_mul, Matrix.smul_mul, bare_mixed hs hp,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.neg_apply, vecMulVec_apply, tint]
  rarith

private theorem cd_wave (hg : Regular g x) (hp : p ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ 1 (fun z => -wav (g z.1) z.2 i) (x, p) :=
  (contDiffAt_pi.mp (contDiffAt_wav
    ((hg.cd.of_le (by norm_num)).comp (f := Prod.fst) (x, p) contDiffAt_fst) contDiffAt_snd
    hg.sliced hp) i).neg

theorem liouville_wave (hg : Regular g x) (hp : p ≠ 0) (i : Fin 4) :
    liouville g (fun y p => -wav (g y) p i) x p = hamVar (g x) p (pd i g x) := by
  obtain ⟨X, rfl, hx⟩ := exists_curve x (tang (g x) p)
  obtain ⟨P, rfl, hP⟩ := exists_curve p (force g (X 0) p)
  have hd := hg.cd.differentiableAt (by decide)
  have he := (hasDerivAt_pi.mp (hasDeriv_wav hd hg.sliced_near hp hx hP) i).neg
  refine ((liouville_path (f := fun y p => -wav (g y) p i)
    (cd_wave hg hp i).differentiableAt_one hx hP).unique he).trans ?_
  simpa [pd] using congrArg Neg.neg (push_dot hd hg.sliced_near hp (Pi.single i 1))

private def rateMap (v : Ten ℝ) : Mat 4 4 →L[ℝ] ℝ :=
  let L : Mat 4 4 →ₗ[ℝ] ℝ :=
    { toFun := fun M => (dualTen M ⬝ᵥ v) / 2
      map_add' := fun _ _ => by rw [map_add, add_dotProduct, add_div]
      map_smul' := fun _ _ => by rw [map_smul, smul_dotProduct, smul_eq_mul, mul_div_assoc]; rfl }
  L.toContinuousLinearMap

theorem density_balance (hg : Regular g x) {B : V 4 → V 3 → ℝ}
    (hB : ∀ p, p ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry B) (x, p))
    (hh : Homo (-4) (B x)) (hz : ∀ p, p ≠ 0 → liouville g B x p = 0)
    (i : Fin 4) {v : Ten ℝ} (hv : pd i g x = mat v) :
    (∑ a, pd a (fun y => (density (g y) (B y) * g y) a i) x) =
      (dualTen (density (g x) (B x)) ⬝ᵥ v) / 2 := by
  have hd := density_shell (hg.cd.of_le (by norm_num)) hg.sliced hB (by simp)
  let f := fun y p => B y p * -wav (g y) p i
  have hcd (p) (hp : p ≠ 0) : ContDiffAt ℝ 1 (Function.uncurry f) (x, p) :=
    (hB p hp).mul (cd_wave hg hp i)
  have hf : Homo (-3) (f x) := by
    intro t p ht hp
    dsimp [f]
    rw [hh ht hp, wav_smul _ _ ht.le, Pi.smul_apply, smul_eq_mul]
    norm_num
    field_simp
  have he (p) (hp : p ≠ 0) :
      rateMap v (B x p • densityKernel (g x) p) =
        tint (rad p) * liouville g f x p := by
    change (dualTen _ ⬝ᵥ v) / 2 = tint (rad p) * liouville g (fun y p => B y p * _) x p
    rw [map_smul, smul_dotProduct, densityKernel_dot, smul_eq_mul,
      liouville_mul g (w := fun y p => -wav (g y) p i) (hB p hp).differentiableAt_one
        (cd_wave hg hp i).differentiableAt_one, hz p hp, liouville_wave hg hp, hv]
    rarith
  have h := weighted_continuity hg hcd hf ((rateMap v).integrable_comp hd.integrable) he
  refine Eq.trans ?_ (h.trans ((rateMap v).integral_comp_comm hd.integrable))
  refine Finset.sum_congr rfl fun a _ => Filter.EventuallyEq.pd_eq ?_
  filter_upwards [hg.sliced_near, hd.eventually (by simp)] with y hs hy
  exact density_mixed hs hy.integrable a i

/-! ## Packed conservation -/

theorem dvg_density {G : Tensor} (hg : ContDiffAt ℝ 2 G x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (mat (G y))) {B : V 4 → V 3 → ℝ}
    (hB : ∀ p, p ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry B) (x, p))
    (hh : Homo (-4) (B x))
    (hz : ∀ p, p ≠ 0 → liouville (Cyl.met G) B x p = 0) :
    dvg (j1 G x)
      (j1 (fun y => dualTen (density (mat (G y)) (B y))) x) = 0 := by
  have hr : Regular (fun y => mat (G y)) x := ⟨mat.contDiff.comp_contDiffAt x hg, hs⟩
  have hd := dualTen.contDiff.comp_contDiffAt x
    (cd_density (hr.cd.of_le (by norm_num)) hr.sliced hB (by simp))
  have hg' := hg.differentiableAt (by decide)
  apply mulVec_injective_iff_det_ne.mpr hr.sliced.det_ne
  rw [mulVec_zero]
  ext i
  simp only [Function.comp_def] at hd
  rw [lower_density_div hg' hr.sliced.det_ne hd.differentiableAt_one]
  simp_rw [dualMat_dualTen_of_isSymm (isSymm_density _ _)]
  rw [density_balance hr hB hh hz i (pd_clm_comp _ hg'), sub_self]
  rfl

theorem divert_stress {G : Tensor} (hg : ContDiffAt ℝ 2 G x)
    (hs : ∀ᶠ y in 𝓝 x, Sliced (mat (G y))) {U : V 4 → V 3 → ℝ}
    (hu : ∀ p, p ≠ 0 → ContDiffAt ℝ 1 (Function.uncurry U) (x, p))
    (hp : ∀ᶠ y in 𝓝 x, Profile 2 (U y))
    (hz : ∀ p, p ≠ 0 → transport (Cyl.met G) U x p = 0) :
    divert G (fun y => stressTen (G y) (U y)) x = 0 := by
  by_cases hx : x = 0
  · rw [hx, divert_at_zero]
  have hb (p) (hn : p ≠ 0) :
      ContDiffAt ℝ 1 (Function.uncurry (phys U)) (x, p) :=
    contDiffAt_promote (k := 2) hx hn (hu _ (dir_eq_zero.not.mpr hn))
  have hm : ContDiffAt ℝ 1 (Cyl.met G) x :=
    mat.contDiff.comp_contDiffAt x (hg.of_le (by norm_num))
  have hl := (transport_zero_iff hm.differentiableAt_one hs hx hp
    (fun p hn => (hu p hn).differentiableAt_one)).mp hz
  have hd : ContDiffAt ℝ 1 (fun y => dualTen (density (mat (G y)) (phys U y))) x :=
    dualTen.contDiff.comp_contDiffAt x (cd_density hm hs.self_of_nhds hb (by simp))
  have he : (fun y => stressTen (G y) (U y)) =ᶠ[𝓝 x]
      fun y => rad y^2 • dualTen (density (mat (G y)) (phys U y)) := by
    filter_upwards [hp, eventually_ne_nhds hx] with y hy hn
    rw [density_phys hy, map_smul, smul_inv_smul₀ (pow_ne_zero _ (rad_eq_zero.not.mpr hn)),
      stressTen_eq]
  rw [divert_congr (EventuallyEq.refl _ _) he, divert_physical hx _ hd.differentiableAt_one,
    dvg_density hg hs hb (promote_homo 2 U x) hl, smul_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
