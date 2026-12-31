module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.REnergyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.BoxIntegral.DivergenceTheorem
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Currents on a cone

A vanishing criterion by the divergence theorem for currents localized by
a barrier on an ordinary four-dimensional future cone. Uniqueness for
symmetric first-order systems, optionally coupled to radial transport
(`Positive.zero`). This will also be used for local comparison with an
arbitrary other collar, coupling two systems of geometric quantities
(curvature and connection differences).

The second half (Dirac reduction) applies this to form systems, giving
the three `EnergyAPI` uniqueness lemmas used for homogeneous error systems
in characteristic existence and local uniqueness (incoming News).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith
section
namespace Stress

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff BigOperators FastInstances

@[expose] public section

def divergence (f : V 4 → V 4) (x : V 4) := ∑ i, pd i f x i

end

/-! ### A box principle -/

section

open MeasureTheory BoxIntegral BoxIntegral.IntegrationParams

/-- If divergence is at most minus a continuous nonnegative function,
and the normal component vanishes on the boundary, that function vanishes. -/
lemma box_principle (I : Box (Fin 4)) {f : V 4 → V 4} {g : V 4 → ℝ}
    (hfc : ContinuousAt f 0)
    (hfd : ∀ x, x ≠ 0 → DifferentiableAt ℝ f x)
    (hface : ∀ i x, x i = I.lower i ∨ x i = I.upper i → f x i = 0)
    (hgc : Continuous g) (hg : 0 ≤ g)
    (hg0 : g 0 = 0)
    (hgs : ∀ x ∉ (I : Set (V 4)), g x = 0)
    (hle : ∀ x ∈ I.Icc, x ≠ 0 → divergence f x ≤ -g x)
    (x : V 4) :
    g x = 0 := by
  classical
  let d := Function.update (fderiv ℝ f) 0 0
  have hf := hasIntegral_GP_divergence_of_forall_hasDerivWithinAt (n := 3)
    I f d {0} (countable_singleton _)
    (by rintro _ rfl; exact hfc.continuousWithinAt)
    (by
      rintro y ⟨-, hy⟩
      rw [show d y = fderiv ℝ f y from Function.update_of_ne hy ..]
      exact (hfd y hy).hasFDerivAt.hasFDerivWithinAt)
  have lo (i : Fin 4) (y : V 3) : f (i.insertNth (I.lower i) y) i = 0 :=
    hface _ _ (.inl (Fin.insertNth_apply_same ..))
  have up (i : Fin 4) (y : V 3) : f (i.insertNth (I.upper i) y) i = 0 :=
    hface _ _ (.inr (Fin.insertNth_apply_same ..))

  simp only [lo, up, sub_self, Finset.sum_const_zero] at hf
  have hcompact := HasCompactSupport.intro I.isCompact_Icc (f := g)
    (fun y hy => hgs y (fun h => hy (Box.coe_subset_Icc h)))
  have hint : HasIntegral I GP g BoxAdditiveMap.volume (∫ y, g y) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hgs]
    exact (hgc.integrable_of_hasCompactSupport hcompact).integrableOn.hasBoxIntegral _ rfl
  by_contra h
  apply (hgc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hcompact hg h).not_ge
  rw [← neg_nonneg]
  refine le_of_tendsto_of_tendsto' hf hint.neg fun π => Finset.sum_le_sum fun J _ => ?_
  rw [BoxAdditiveMap.volume_apply, BoxAdditiveMap.volume_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (J.lower_le_upper j))
  beta_reduce
  by_cases hy : π.tag J = 0
  · simp [hy, d, hg0]
  · rw [show d (π.tag J) = fderiv ℝ f _ from Function.update_of_ne hy ..]
    exact hle _ (π.tag_mem_Icc J) hy

end

/-! ### Flattening the cone

Use the coefficient of the radial direction cosines as Jacobian cofactors in
the change from the flattened half-space back to the cone. This avoids any derivative
bounds on the current near the origin.
-/

section

private def into (x : V 4) : V 4 := tx (rad x) (sp x)
private def pull (f : V 4 → V 4) (x : V 4) : V 4 :=
  tx (f (into x) 0 - ∑ i : Fin 3, dir x i.succ * f (into x) i.succ)
     (fun i => dir x 0 * f (into x) i.succ)

variable {x : V 4} {f : V 4 → V 4}

private lemma into_diff (hx : x ≠ 0) : DifferentiableAt ℝ into x :=
  (differentiableAt_rad hx).tx (differentiable_sp x)

private lemma pull_div (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (into x)) :
    DifferentiableAt ℝ (pull f) x ∧
    divergence (pull f) x = dir x 0 * divergence f (into x) := by
  let g := f ∘ into
  have hg : DifferentiableAt ℝ g x := hf.comp x (into_diff hx)
  have hd := differentiableAt_dir hx
  have mul (i j : Fin 4) : DifferentiableAt ℝ (fun y => dir y i * g y j) x :=
    (differentiableAt_pi.mp hd i).mul (differentiableAt_pi.mp hg j)
  let F (i : Fin 3) (y : V 4) := dir y i.succ * g y i.succ
  have hF (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (F i) x := mul _ _
  have hsum := DifferentiableAt.fun_sum hF
  have hg0 := differentiableAt_pi.mp hg 0
  have hp : DifferentiableAt ℝ (pull f) x := (hg0.sub hsum).tx
    (differentiableAt_pi.mpr (fun _ => mul _ _))
  refine ⟨hp, ?_⟩
  have pdi (i : Fin 4) : pd i into x = tx (dir x i) (sp (Pi.single i 1)) := by
    unfold into
    rw [pd_tx (differentiableAt_rad hx) (differentiable_sp x), pd_sp, pd, fderiv_rad hx,
      dotProduct_single, mul_one]

  have g0 : pd 0 g x = dir x 0 • pd 0 f (into x) := by
    rw [pd_comp hf (into_diff hx), pdi, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
    simp [sp_single_zero]
  have gi (i : Fin 3) :
      pd i.succ g x = dir x i.succ • pd 0 f (into x) + pd i.succ f (into x) := by
    rw [pd_comp hf (into_diff hx), pdi, fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
    simp [sp_single_succ, Pi.single_apply, ite_smul]
  have dm (i j k : Fin 4) :
      pd i (fun y => dir y j * g y k) x = pd i dir x j * g x k + dir x j * pd i g x k := by
    rw [pd_fun_mul (differentiableAt_pi.mp hd j) (differentiableAt_pi.mp hg k),
        pd_apply hd, pd_apply hg]
  rw [divergence, Fin.sum_univ_succ, divergence, Fin.sum_univ_succ (n := 3), ← pd_apply hp 0]
  change pd 0 (fun y => g y 0 - ∑ i, F i y) x + _ = _
  rw [pd_fun_sub hg0 hsum, pd_fun_sum hF, pd_apply hg, g0, Pi.smul_apply, smul_eq_mul,
    mul_add, sub_add_eq_add_sub, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : pd 0 dir x i.succ = pd i.succ dir x 0 := by
    simp [pd, fderiv_dir hx, mul_comm]
  rw [← pd_apply hp]
  simp only [pull, tx_succ]
  change pd _ (fun y => dir y 0 * g y i.succ) _ - pd 0 (fun y => dir y i.succ * g y i.succ) _ = _
  rw [dm, dm, g0, gi, e, Pi.add_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rarith

private lemma rad_tx_sq (s : ℝ) (y : V 3) :
    rad (tx s y) ^ 2 = s ^ 2 + rad y ^ 2 := by
  rw [rad_sq, dotProduct, Fin.sum_univ_succ, rad_sq y]
  simp [sq, dotProduct]

private lemma into_mem (x : V 4) : into x ∈ cone := by
  change rad (sp (into x)) ≤ rad x
  rw [into, sp_tx]
  refine le_of_sq_le_sq ?_ (rad_nonneg _)
  rw [← tx_sp x, sp_tx, rad_tx_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma pull_face (hx : x 0 = 0)
    (h : ∀ z : V 4, rad (sp z) = z 0 → nu z ⬝ᵥ f z = 0)
    (hf : f 0 = 0) : pull f x 0 = 0 := by
  rw [pull, tx_zero]
  rcases eq_or_ne x 0 with rfl | hne
  · simp [into, hf]
  apply (mul_eq_zero.mp (_ : rad x * _ = 0)).resolve_left (rad_pos_iff.mpr hne).ne'
  rw [mul_sub, Finset.mul_sum]
  have hr (i) : rad x * dir x i = x i := congrFun (rad_smul_dir x) i
  simp_rw [← mul_assoc, hr]
  have H : rad (sp (into x)) = into x 0 := by
    rw [into, tx_zero, sp_tx, ← tx_sp x, sp_tx, hx]
    refine (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp ?_
    rw [rad_tx_sq, zero_pow (by decide), zero_add]
  simpa [nu, into, dotProduct, Fin.sum_univ_succ, sp_apply, sub_eq_add_neg] using h _ H

private lemma cont_mul_dir_zero (i : Fin 4) {h : V 4 → ℝ}
    (hc : Continuous h) (h0 : h 0 = 0) :
    Continuous (fun x => dir x i * h x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases ne_or_eq x 0 with hx | rfl
  · exact (continuousAt_pi.mp (differentiableAt_dir hx).continuousAt i).mul hc.continuousAt
  unfold ContinuousAt
  beta_reduce
  rw [h0, mul_zero]
  refine squeeze_zero_norm (a := fun y => ‖h y‖) (fun y => ?_)
    (by simpa only [h0, norm_zero] using (hc.tendsto 0).norm)
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  refine (norm_le_pi_norm (dir y) i).trans ((norm_le_rad _).trans ?_)
  by_cases hy : y = 0
  · simp [hy]
  · exact le_of_eq (rad_dir hy)

open BoxIntegral

private lemma flat_result {f : V 4 → V 4}
    (hc : Continuous (f ∘ into))
    (hf : ∀ z ∈ cone, z ≠ 0 → DifferentiableAt ℝ f z)
    (h0 : f 0 = 0) (hpos : ∀ z ∈ cone, 0 ≤ f z 0)
    (hface : ∀ z : V 4, rad (sp z) = z 0 → nu z ⬝ᵥ f z = 0)
    (hsupp : ∃ R > (0 : ℝ), ∀ z ∈ cone, R ≤ z 0 → f z = 0)
    (hdiv : ∀ z ∈ cone, z ≠ 0 → divergence f z ≤ -(f z 0))
    (x : V 4) (hx : 0 < x 0) :
    f (into x) 0 = 0 := by
  obtain ⟨R, hR, hs⟩ := hsupp
  let I : Box (Fin 4) := ⟨tx 0 (fun _ => -R), fun _ => R,
    Fin.cases hR fun i => by rw [tx_succ]; exact (neg_lt_zero.mpr hR).trans hR⟩
  have hmem {y : V 4} (hy : rad y < R) (i : Fin 4) :
      -R < y i ∧ y i < R :=
    abs_lt.mp (lt_of_le_of_lt ((norm_le_pi_norm y i).trans (norm_le_rad _)) hy)
  have hc' (i j : Fin 4) : Continuous (fun y => dir y i * f (into y) j) :=
    cont_mul_dir_zero i (continuous_pi_iff.mp hc j) (by simp [into, h0])
  have nz (y : V 4) (hy : y ≠ 0) : into y ≠ 0 :=
    fun e => (rad_pos_iff.mpr hy).ne' (congrFun e 0)
  have pd (y) (hy : y ≠ 0) := pull_div hy (hf _ (into_mem y) (nz y hy))
  have hbig (y : V 4) (hy : ¬ rad y < R) : f (into y) = 0 :=
    hs _ (into_mem y) (le_of_not_gt hy)
  let g := fun y => max 0 (dir y 0 * f (into y) 0)
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hdx : 0 < dir x 0 := mul_pos (inv_pos.mpr (rad_pos_iff.mpr hx')) hx
  suffices g x = 0 by
    have : dir x 0 * f (into x) 0 = 0 := le_antisymm
      ((le_max_right _ _).trans_eq this) (mul_nonneg hdx.le (hpos _ (into_mem _)))
    exact (mul_eq_zero.mp this).resolve_left hdx.ne'
  refine box_principle I ?_ (fun y h => (pd y h).1) ?_
    ((continuous_const (y := (0 : ℝ))).max (hc' 0 0))
    (fun _ => le_max_left ..) (by simp) ?_ ?_ x
  · exact Continuous.continuousAt (((continuous_pi_iff.mp hc 0).sub
      (continuous_finsetSum _ fun _ _ => hc' _ _)).tx (continuous_pi fun _ => hc' _ _))
  · intro i y hy
    by_cases hr : rad y < R
    · rcases hy with hy | hy
      · cases i using Fin.cases with
        | zero => exact pull_face hy hface h0
        | succ i =>
          change _ = tx 0 (fun _ => -R) i.succ at hy
          rw [tx_succ] at hy
          exact ((hmem hr i.succ).1.ne' hy).elim
      · exact ((hmem hr i).2.ne hy).elim
    · cases i using Fin.cases <;> simp [pull, hbig y hr]
  · intro y hy
    by_cases hr : rad y < R
    · apply max_eq_left
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (hpos _ (into_mem _))
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (rad_nonneg _))
        (le_of_not_gt fun h => hy ?_)
      intro i
      refine ⟨?_, (hmem hr i).2.le⟩
      cases i using Fin.cases with
      | zero => exact h
      | succ i => simpa [I] using (hmem hr i.succ).1
    · simp [hbig y hr]
  · intro y hy hne
    have hp : 0 ≤ dir y 0 := mul_nonneg (inv_nonneg.mpr (rad_nonneg _)) (hy.1 0)
    rw [(pd y hne).2, max_eq_right (mul_nonneg hp (hpos _ (into_mem _))), ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hdiv _ (into_mem _) (nz y hne)) hp

end

/-- On the closed cone, suppose `f` has nonnegative time component and divergence at
most minus that component. If it has zero cone flux and vanishes for large times,
its time component vanishes. A singularity (in derivatives) is allowed at the apex. -/
public theorem current_zero {f : V 4 → V 4}
    (hc : ContinuousOn f cone) (hf : ∀ z ∈ cone, z ≠ 0 → DifferentiableAt ℝ f z)
    (h0 : f 0 = 0) (hpos : ∀ z ∈ cone, 0 ≤ f z 0)
    (hface : ∀ z : V 4, rad (sp z) = z 0 → nu z ⬝ᵥ f z = 0)
    (hsupp : ∃ R > (0 : ℝ), ∀ z ∈ cone, R ≤ z 0 → f z = 0)
    (hdiv : ∀ z ∈ cone, z ≠ 0 → divergence f z ≤ -(f z 0))
    (z : V 4) (hz : z ∈ cone) : f z 0 = 0 := by
  have H := hc.comp_continuous (continuous_rad.tx continuous_sp) into_mem
  let s := Real.sqrt ((z 0)^2 - rad (sp z)^2)
  have he : into (tx s (sp z)) = z := by
    have ht : 0 ≤ z 0 := (rad_nonneg _).trans hz
    have h : rad (tx s (sp z)) = z 0 := by
      refine (sq_eq_sq₀ (rad_nonneg _) ht).mp ?_
      rw [rad_tx_sq, Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (rad_nonneg _) hz 2)),
        sub_add_cancel]
    rw [into, h, sp_tx, tx_sp]
  have h : EqOn (fun t => f (into (tx t (sp z))) 0) (fun _ => 0) (Ioi 0) :=
    fun t ht => flat_result H hf h0 hpos hface hsupp hdiv _ ht
  rw [← he]
  exact h.closure ((continuous_pi_iff.mp H 0).comp (continuous_id.tx continuous_const))
    continuous_const (show s ∈ closure _ from by rw [closure_Ioi]; exact Real.sqrt_nonneg _)

/-! ### Localization -/

variable {K : Set (V 4)} {g : V 4 → Mat 4 4} {c : V 4 → ℝ} {x : V 4}

private lemma isClosed_cone : IsClosed cone :=
  isClosed_le (continuous_rad.comp continuous_sp) (continuous_apply 0)

private lemma zero_mem_cone : (0 : V 4) ∈ cone := by simp [cone]

lemma cutoff_tip (h : Cut K g c) (hx : x ∈ cone) (hp : 0 < c x) : 0 < c 0 := by
  let f := fun t : ℝ => c (t • x)
  have dc := h.cd.differentiable one_ne_zero
  have df (t) : HasDerivAt f (fderiv ℝ c (t • x) x) t :=
    (dc _).hasFDerivAt.comp_hasDerivAt _ (by simpa using (hasDerivAt_id' t).smul_const x)
  have anti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).differentiableAt.differentiableWithinAt)
    rw [interior_Ici]
    intro t ht
    rw [(df t).deriv]
    by_cases hs : t • x ∈ tsupport c
    · rw [← mul_le_mul_iff_right₀ (mem_Ioi.mp ht), mul_zero, ← smul_eq_mul, ← map_smul]
      apply h.radial _ (h.safe ⟨_, hs⟩)
      show rad _ ≤ _
      rw [sp_smul, rad_smul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hx (le_of_lt ht)
    rw [fderiv_of_notMem_tsupport _ hs, zero_apply]
  exact hp.trans_le (by
    simpa [f] using anti self_mem_Ici (mem_Ici.mpr zero_le_one) zero_le_one)

public lemma cutoff_mem (h : Cut K g c) (hx : x ∈ cone) (hp : 0 < c x) : x ∈ K :=
  h.safe ⟨hx, subset_tsupport _ hp.ne'⟩

lemma divergence_smul {J : V 4 → V 4}
    (hc : DifferentiableAt ℝ c x) (hJ : DifferentiableAt ℝ J x) :
    divergence (fun y => c y • J y) x =
      fderiv ℝ c x (J x) + c x * divergence J x := by
  simp only [divergence, pd_fun_smul hc hJ, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    fderiv_apply_eq_sum_pd, mul_comm (pd _ _ _)]

lemma compact_O {S : Set (V 4)} (hs : IsCompact S) {u v : V 4 → ℝ}
    (h : ∀ x ∈ S, u =O[𝓝[S] x] v) : ∃ C : ℝ, ∀ x ∈ S, |u x| ≤ C * |v x| := by
  apply hs.induction_on (p := fun t => ∃ C : ℝ, ∀ x ∈ t, |u x| ≤ C * |v x|)
  · exact ⟨0, by simp⟩
  · rintro _ _ sub ⟨C, hC⟩; exact ⟨C, fun x hx => hC x (sub hx)⟩
  · rintro _ _ ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨max C D, ?_⟩
    rintro x (hx|hx)

    · exact (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    · exact (hD x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · intro x hx
    obtain ⟨C, hC⟩ := (h x hx).isBigOWith
    exact ⟨_, hC.bound, C, fun _ hy => hy⟩

private def damp (C : ℝ) (x : V 4) := Real.exp (-(C+1) * x 0)

private lemma damp_deriv (C : ℝ) (x : V 4) :
    HasFDerivAt (damp C)
      (damp C x • (-(C+1) • (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ))) x :=
  ((ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.const_mul _).exp

/-- Localizing a current on a spacetime sub-domain. -/
lemma cutoff_zero (h : Cut K g c) {J : V 4 → V 4} (hc : ContinuousWithinAt J cone 0)
    (dJ : ∀ x ∈ K, x ≠ 0 → DifferentiableAt ℝ J x)
    (h0 : J 0 = 0) (hpos : ∀ x ∈ K, 0 ≤ J x 0)
    (hface : ∀ x ∈ K, 0 < c x → rad (sp x) = x 0 → nu x ⬝ᵥ J x = 0)
    (hdc : ∀ x ∈ K, fderiv ℝ c x (J x) ≤ 0)
    (C : ℝ) (hdiv : ∀ x ∈ cone ∩ tsupport c, x ≠ 0 → divergence J x ≤ C * J x 0)
    (z : V 4) (hz : z ∈ cone) (hz' : 0 < c z) :
    J z 0 = 0 := by
  let D := damp C
  let f := fun x => D x • (c x • J x)
  have pos (x) : 0 < D x := Real.exp_pos _
  have dD (x) := (damp_deriv C x).differentiableAt
  have dc := h.cd.differentiable one_ne_zero
  have off {x} (hx : x ∉ tsupport c) : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [f, hy]
  have df (x) (hx : x ∈ cone) (hn : x ≠ 0) : DifferentiableAt ℝ f x := by
    by_cases hs : x ∈ tsupport c
    · exact (dD x).smul ((dc x).smul (dJ x (h.safe ⟨hx, hs⟩) hn))
    · exact differentiableAt_const _ |>.congr_of_eventuallyEq (off hs)
  suffices f z 0 = 0 by
    simpa [f, (pos z).ne', hz'.ne'] using this
  refine current_zero ?_ df (by simp [f, h0]) ?_ ?_ ?_ ?_ z hz
  · intro x hx
    by_cases hn : x = 0
    · subst x
      exact (dD 0).continuousAt.continuousWithinAt.smul
        ((dc 0).continuousAt.continuousWithinAt.smul hc)
    · exact (df x hx hn).continuousAt.continuousWithinAt
  · intro x hx
    rcases (h.nonneg x).eq_or_lt with hp | hp
    · simp [f, ← hp]
    · exact mul_nonneg (pos x).le (mul_nonneg hp.le (hpos x (cutoff_mem h hx hp)))
  · intro x hx
    rcases (h.nonneg x).eq_or_lt with hp | hp
    · simp [f, ← hp]
    · simp [f, dotProduct_smul, hface x (cutoff_mem h hx.le hp) hp hx]
  · obtain ⟨R, hR⟩ := (h.compact.image (continuous_apply 0)).bddAbove
    exact ⟨max 0 R + 1, by positivity, fun x _ hx => (off fun hs =>
      (hR (mem_image_of_mem _ hs)).not_gt
        (lt_of_lt_of_le (by linarith [le_max_right 0 R]) hx)).eq_of_nhds⟩
  · intro x hx hn
    by_cases hs : x ∈ tsupport c
    · have hxK := h.safe ⟨hx, hs⟩
      have dj := dJ x hxK hn
      rw [divergence_smul (dD x) ((dc x).fun_smul dj), divergence_smul (dc x) dj,
          (damp_deriv C x).fderiv]
      change D x * (-(C+1) * (c x * J x 0)) + D x * _ ≤ -(D x * (c x * J x 0))
      rw [← mul_add, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (pos x).le
      have H := mul_le_mul_of_nonneg_left (hdiv x ⟨hx, hs⟩ hn) (h.nonneg x)
      linarith only [H, hdc x hxK]
    · simp [divergence, pd, (off hs).fderiv_eq, (off hs).eq_of_nhds]

/-! ### Adding a transport component -/

open Asymptotics

public lemma norm_cone (hx : x ∈ cone) : ‖x‖ = x 0 := by
  have h₀ : ‖sp x‖ ≤ x 0 := (norm_le_rad _).trans hx
  rw [← tx_sp x, tx_zero, norm_tx, Real.norm_eq_abs,
    abs_of_nonneg ((norm_nonneg _).trans h₀), max_eq_left h₀]

lemma div_add {f g : V 4 → V 4} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    divergence (fun y => f y + g y) x = divergence f x + divergence g x := by
  simp [divergence, pd_fun_add hf hg, Finset.sum_add_distrib]

lemma div_congr {f g : V 4 → V 4} (h : f =ᶠ[𝓝 x] g) :
    divergence f x = divergence g x := by simp only [divergence, pd, h.fderiv_eq]

private def mixed (j : V 4 → V 4) (a : V 4 → ℝ) (x : V 4) : V 4 :=
  (x 0 * x 0)⁻¹ • (x 0 • j x + a x • x)

private lemma div_mixed {j : V 4 → V 4} {a : V 4 → ℝ}
    (h : x 0 ≠ 0) (dj : DifferentiableAt ℝ j x) (da : DifferentiableAt ℝ a x) :
    DifferentiableAt ℝ (mixed j a) x ∧
      x 0 * mixed j a x 0 = j x 0 + a x ∧
      (x 0 * x 0) * divergence (mixed j a) x =
        x 0 * divergence j x + (fderiv ℝ a x x + 2 * a x) - j x 0 := by
  let dt := (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)
  have ht : HasFDerivAt (fun y : V 4 => y 0) dt x := dt.hasFDerivAt
  have hsq := ht.fun_mul ht
  have dp := ht.differentiableAt.fun_smul dj
  have dq := da.fun_smul differentiableAt_fun_id
  have df : DifferentiableAt ℝ (mixed j a) x :=
    (hsq.differentiableAt.inv (mul_ne_zero h h)).smul (dp.add dq)
  have hx : x 0 * mixed j a x 0 = j x 0 + a x := by
    show _ * (_ * (x 0 * j x 0 + a x * x 0)) = _
    field_simp
  refine ⟨df, hx, ?_⟩
  have he : (fun y => (y 0 * y 0) • mixed j a y) =ᶠ[𝓝 x] fun y => y 0 • j y + a y • y := by
    filter_upwards [ht.continuousAt.eventually_ne h] with y hy
    exact smul_inv_smul₀ (mul_ne_zero hy hy) _
  have hd : divergence (fun y => y) x = 4 := by simp [divergence, pd]
  have eq := div_congr he
  rw [divergence_smul hsq.differentiableAt df, div_add dp dq,
    divergence_smul ht.differentiableAt dj, divergence_smul da differentiableAt_fun_id,
    hsq.fderiv, ht.fderiv, hd] at eq
  simp [dt] at eq
  rarith [eq, hx]

private lemma mixed_cont {j : V 4 → V 4} {a : V 4 → ℝ}
    (hj : j =O[𝓝[cone] 0] (fun y => y 0 ^ 2))
    (ha : a =O[𝓝[cone] 0] (fun y => y 0 ^ 2)) :
    ContinuousWithinAt (mixed j a) cone 0 := by
  unfold ContinuousWithinAt
  rw [show mixed j a 0 = 0 by simp [mixed]]
  refine IsBigO.trans_tendsto ?_ ((continuous_apply 0).continuousWithinAt)
  have hx : (fun y => y) =O[𝓝[cone] 0] (fun y => y 0) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [one_mul, norm_cone hy]
    exact le_abs_self _
  have hp := (isBigO_refl (fun y : V 4 => y 0) _).smul hj
  have hq := ha.smul hx
  simp_rw [smul_eq_mul] at hp hq
  simp_rw [mul_comm (_ ^ _)] at hq
  have hf := (isBigO_refl (fun y : V 4 => (y 0 * y 0)⁻¹) _).smul (hp.add hq)
  refine hf.congr' .rfl (.of_forall fun y => ?_)
  change (y 0 * y 0)⁻¹ * (y 0 * y 0 ^ 2) = y 0
  by_cases h : y 0 = 0
  · simp [h]
  · field_simp

/-- Couple a PDE current to a scalar transport density. The density
need not be controlled on the cone: it travels along Euler rays and the
flux it contributes is automatically zero there.

The `t^{-1}` weight for the PDE current gives a good term. The
`t^{-2}` weight for the transport term is chosen for exact cancellation
with the `+2` in the transport law. -/
public lemma mixed_zero (hk : K ⊆ cone) (h : Cut K g c)
    {j : V 4 → V 4} {a : V 4 → ℝ}
    (dj : ∀ x ∈ K, DifferentiableAt ℝ j x)
    (da : ∀ x ∈ K, DifferentiableAt ℝ a x)
    (tip : 0 ∈ K → 0 < c 0 →
      j =O[𝓝[cone] 0] (fun y => y 0 ^ 2) ∧ a =O[𝓝[cone] 0] (fun y => y 0 ^ 2))
    (pos : ∀ x ∈ K, 0 ≤ j x 0 ∧ 0 ≤ a x)
    (face : ∀ x ∈ K, 0 < c x → rad (sp x) = x 0 → nu x ⬝ᵥ j x = 0)
    (hd : ∀ x ∈ K, fderiv ℝ c x (j x) ≤ 0)
    (bounds : ∀ x ∈ K,
      divergence j =O[𝓝[K] x] (fun y => j y 0 + a y) ∧
      (fun y => fderiv ℝ a y y + 2 * a y) =O[𝓝[K] x] (fun y => y 0 * (j y 0 + a y)))
    (z : V 4) (hz : z ∈ K) (hp : 0 < c z) : j z 0 + a z = 0 := by
  have htip := cutoff_tip h (hk hz) hp
  obtain ⟨tj, ta⟩ := tip (cutoff_mem h zero_mem_cone htip) htip
  rcases eq_or_ne z 0 with rfl | hn
  · rw [tj.eq_zero_imp.self_of_nhdsWithin zero_mem_cone (by simp),
      ta.eq_zero_imp.self_of_nhdsWithin zero_mem_cone (by simp)]
    simp
  let R := fun x => x 0 * divergence j x + (fderiv ℝ a x x + 2 * a x)
  have hr (x) (hx : x ∈ K) : R =O[𝓝[K] x] (fun y => y 0 * (j y 0 + a y)) :=
    ((isBigO_refl (fun y : V 4 => y 0) _).mul (bounds x hx).1).add (bounds x hx).2
  obtain ⟨C, hC⟩ := compact_O (h.compact.inter_left isClosed_cone)
    (fun x hx => (hr x (h.safe hx)).mono (nhdsWithin_mono _ h.safe))
  have nn {x} (hx : x ∈ K) : 0 ≤ x 0 := (norm_cone (hk hx)) ▸ norm_nonneg x
  have nz {x} (hx : x ∈ K) (hn : x ≠ 0) : 0 < x 0 := (norm_cone (hk hx)) ▸ norm_pos_iff.mpr hn
  have eq {x} hx hn := div_mixed (nz hx hn).ne' (dj x hx) (da x hx)
  have h0 : mixed j a 0 = 0 := by simp [mixed]
  suffices mixed j a z 0 = 0 by rw [← (eq hz hn).2.1, this, mul_zero]
  refine cutoff_zero h (mixed_cont tj ta) (fun _ hx hn => (eq hx hn).1)
    h0 ?_ ?_ ?_ C ?_ z (hk hz) hp
  · intro x hx
    apply mul_nonneg (inv_nonneg.mpr (mul_nonneg (nn hx) (nn hx)))
    exact add_nonneg (mul_nonneg (nn hx) (pos x hx).1) (mul_nonneg (pos x hx).2 (nn hx))
  · intro x hx hc hr
    have hnu : nu x ⬝ᵥ x = 0 := by
      rw [nu, dotProduct, Fin.sum_univ_succ, tx_zero]
      simp only [tx_succ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      change _ + -(sp x ⬝ᵥ sp x) = 0
      rw [← rad_sq, hr, sq, add_neg_cancel]
    simp [mixed, dotProduct_add, dotProduct_smul, face x hx hc hr, hnu]
  · intro x hx
    simp only [mixed, map_add, map_smul, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mul_nonneg (nn hx) (nn hx)))
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (nn hx) (hd x hx))
      (mul_nonpos_of_nonneg_of_nonpos (pos x hx).2 (h.radial x hx))
  · intro x hx' hne
    have hx := h.safe hx'
    rw [← mul_le_mul_iff_right₀ (mul_pos (nz hx hne) (nz hx hne)),
        (eq hx hne).2.2, mul_left_comm _ C, mul_assoc, (eq hx hne).2.1]
    refine (sub_le_self _ (pos x hx).1).trans ?_
    simpa only [abs_of_nonneg (mul_nonneg (nn hx) (add_nonneg (pos x hx).1 (pos x hx).2))]
      using (le_abs_self _).trans (hC x hx')

/-! ### Estimates for finite arrays -/

open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

public section

variable {ι κ σ ν : Type} [Fintype ι] [Fintype κ] [Fintype σ]

section

variable {X : Type} {l : Filter X} {r s : X → ℝ}
variable {E W : Type} [NormedAddCommGroup E] [NormedAddCommGroup W]

lemma Opi {u : X → W} {f : X → ι → E}
    (h : ∀ i, (fun x => f x i) =O[l] u) : f =O[l] u := isBigO_pi.mpr h

lemma OP {u : X → W} {f : X → ι → E}
    (h : f =O[l] u) (i : ι) : (fun x => f x i) =O[l] u := isBigO_pi.mp h i

lemma OM {u : X → W} {f : X → Matrix ι κ E}
    (h : f =O[l] u) (i : ι) (j : κ) : (fun x => f x i j) =O[l] u :=
  OP (OP (f := fun x i j => f x i j) h i) j

lemma Omat {u : X → W} {f : X → Matrix ι κ E}
    (h : ∀ i j, (fun x => f x i j) =O[l] u) : f =O[l] u :=
  Opi (f := fun x i j => f x i j) fun i => Opi (h i)

lemma Odot {f g : X → ι → ℝ} (hf : f =O[l] r) (hg : g =O[l] s) :
    (fun x => f x ⬝ᵥ g x) =O[l] (fun x => r x * s x) := by
  exact .fun_sum (fun i _ => (OP hf i).mul (OP hg i))

lemma Omv {f : X → Matrix ι κ ℝ} {g : X → κ → ℝ} (hf : f =O[l] r) (hg : g =O[l] s) :
    (fun x => f x *ᵥ g x) =O[l] (fun x => r x * s x) :=
  Opi fun i => Odot (Opi (OM hf i)) hg

lemma Omm {f : X → Matrix ι κ ℝ} {g : X → Matrix κ σ ℝ}
    (hf : f =O[l] r) (hg : g =O[l] s) :
    (fun x => f x * g x) =O[l] (fun x => r x * s x) :=
  Omat fun i j => Odot (Opi (OM hf i)) (Opi fun k => OM hg k j)

lemma Omv_basis {f : X → Matrix ι κ ℝ} {g : X → κ → ℝ}
    (hf : f =O[l] (fun _ => (1 : ℝ))) (hg : g =O[l] r) :
    (fun x => f x *ᵥ g x) =O[l] r := by
  simpa only [one_mul] using Omv hf hg

lemma Obil {n : ℕ} {f g : X → V n} {M : X → Mat n n}
    (hf : f =O[l] r) (hM : M =O[l] (fun _ => (1 : ℝ))) (hg : g =O[l] s) :
    (fun x => bil (M x) (f x) (g x)) =O[l] (fun x => r x * s x) :=
  Odot hf (Omv_basis hM hg)

end

end

/-! ### Symmetric first-order systems

There can be many fields in the first-order system, but the principal
part acts on the same finite component space for each field. Thus write
the transport variables as scalars, but the other fields in blocks.
-/

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

@[expose] public section

/-- Principal matrices and symmetrizer assumptions for uniqueness. -/
structure Positive (K : Set (V 4)) (g : V 4 → Mat 4 4)
    (b : V 4 → Fin 4 → Mat n n) (L : V 4 → ℝ) : Prop where
  cd : ∀ x ∈ K, ContDiffAt ℝ 1 b x
  symm : ∀ x ∈ K, ∀ i, (b x i).IsSymm
  /-- L a strictly positive lower bound for the time current. -/
  lower : ∀ x ∈ K, ∀ v : V n, L x * (v ⬝ᵥ v) ≤ bil (b x 0) v v
  cont : ∀ x ∈ K, ContinuousAt L x
  pos : ∀ x ∈ K, 0 < L x
  causal : ∀ x ∈ K, ∀ v : V n,
    let J := fun i => bil (b x i) v v
    bil (g x) J J ≤ 0

end

variable {b : V 4 → Fin 4 → Mat n n} {L : V 4 → ℝ}
variable {u : V 4 → ι → V n} {v : V 4 → κ → ℝ}

namespace Positive

private def val (u : V 4 → ι → V n) (v : V 4 → κ → ℝ) (x : V 4) : ℝ :=
  ‖(u x, v x)‖

private def vec (b : V 4 → Fin 4 → Mat n n) (u : V 4 → ι → V n) (x : V 4) (i : Fin 4) :=
  ∑ j, bil (b x i) (u x j) (u x j)

private def dens (v : V 4 → κ → ℝ) (x : V 4) := v x ⬝ᵥ v x

private lemma dotProduct_self_nonneg (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma nn (h : Positive K g b L) (hx : x ∈ K) (w : V n) : 0 ≤ bil (b x 0) w w :=
  (mul_nonneg (h.pos x hx).le (dotProduct_self_nonneg _)).trans (h.lower x hx w)

private lemma sq_pi_le {E : Type} [NormedAddCommGroup E]
    {R : ι → ℝ} {f : ι → E} (h : ∀ i, ‖f i‖ ^ 2 ≤ R i) :
    ‖f‖ ^ 2 ≤ ∑ i, R i := by
  have hr i (_ : i ∈ Finset.univ) := (sq_nonneg _).trans (h i)
  rw [← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg hr)]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  exact Real.le_sqrt_of_sq_le ((h i).trans (Finset.single_le_sum hr (Finset.mem_univ _)))

private lemma sq_dot (w : ι → ℝ) : ‖w‖ ^ 2 ≤ w ⬝ᵥ w :=
  sq_pi_le (by intro i; simp [Real.norm_eq_abs, sq_abs, ← sq])

private lemma u_le (h : Positive K g b L) (hx : x ∈ K) :
    ‖u x‖ ^ 2 ≤ (L x)⁻¹ * vec b u x 0 := by
  rw [vec, Finset.mul_sum]
  refine sq_pi_le fun j => (sq_dot _).trans ?_
  rw [le_inv_mul_iff₀ (h.pos x hx)]
  exact h.lower x hx _

private lemma val_le (h : Positive K g b L) (hx : x ∈ K) :
    (val u v x)^2 ≤ ((L x)⁻¹ + 1) * (vec b u x 0 + dens v x) := by
  have hv : 0 ≤ dens v x := dotProduct_self_nonneg _
  have hu : 0 ≤ vec b u x 0 := Finset.sum_nonneg fun _ _ => nn h hx _
  have hl : 0 ≤ (L x)⁻¹ := inv_nonneg.mpr (h.pos x hx).le
  rw [val, Prod.norm_def]
  cases le_total ‖u x‖ ‖v x‖ with
  | inr hle =>
    rw [max_eq_left hle]
    exact (u_le h hx).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right hv) hu (by positivity))
  | inl hle =>
    rw [max_eq_right hle]
    exact (sq_dot _).trans ((le_add_of_nonneg_left hu).trans
      (le_mul_of_one_le_left (add_nonneg hu hv) (le_add_of_nonneg_left hl)))

private lemma val_O (h : Positive K g b L) (hx : x ∈ K) :
    (fun y => val u v y ^ 2) =O[𝓝[K] x] (fun y => vec b u y 0 + dens v y) := by
  have he : ContinuousAt (fun y => (L y)⁻¹ + 1) x :=
    ((h.cont x hx).inv₀ (h.pos x hx).ne').add continuousAt_const
  have hg := ((he.isBigO_one ℝ).mono (nhdsWithin_le_nhds (s := K))).mul
    (isBigO_refl (fun y => vec b u y 0 + dens v y) _)
  simp only [one_mul] at hg
  refine (IsBigO.of_norm_eventuallyLE ?_).trans hg
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using (val_le (u := u) (v := v) h hy)

private def sys (b : V 4 → Fin 4 → Mat n n) (u : V 4 → ι → V n)
    (x : V 4) (j : ι) := ∑ i, b x i *ᵥ pd i u x j

private def defect (b : V 4 → Fin 4 → Mat n n) (u : V 4 → ι → V n) (x : V 4) :=
  ∑ j, ((∑ i, bil (pd i b x i) (u x j) (u x j)) + 2 * (u x j ⬝ᵥ sys b u x j))

private lemma div_vec (h : Positive K g b L) (hx : x ∈ K)
    (du : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (vec b u) x ∧ divergence (vec b u) x = defect b u x := by
  have db := (h.cd x hx).differentiableAt one_ne_zero
  have db' := differentiableAt_pi.mp db
  have du' := differentiableAt_pi.mp du
  have dp (i j) (_ : j ∈ Finset.univ) :=
    (du' j).dotProduct ((db' i).matrix_mulVec (du' j))
  have d : DifferentiableAt ℝ (vec b u) x :=
    differentiableAt_pi.mpr (fun i => .fun_sum (dp i))
  refine ⟨d, ?_⟩
  unfold divergence defect sys
  simp_rw [dotProduct_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pd_apply d]
  simp only [vec, bil]
  rw [pd_fun_sum (dp i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_dotProduct (du' j) ((db' i).matrix_mulVec (du' j)),
      pd_matrix_mulVec (db' i) (du' j), pd_apply db, pd_apply du, dotProduct_add]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.symm x hx i, dotProduct_comm]
  rarith

private lemma div_O (h : Positive K g b L) (hx : x ∈ K)
    (du : ∀ y ∈ K, DifferentiableAt ℝ u y)
    (hu : sys b u =O[𝓝[K] x] (fun y => (u y, v y))) :
    divergence (vec b u) =O[𝓝[K] x] (fun y => vec b u y 0 + dens v y) := by
  have he : divergence (vec b u) =ᶠ[𝓝[K] x] defect b u := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_vec h hy (du y hy)).2
  refine (.trans ?_ (val_O h hx) : defect b u =O[_] _).congr' he.symm .rfl
  unfold defect
  simp_rw [sq]
  have ob i := (((h.cd x hx).pd i (m := 0) (by simp)).continuousAt.isBigO_one ℝ).mono
    (nhdsWithin_le_nhds (s := K))
  have ou : u =O[𝓝[K] x] val u v := isBigO_fst_prod.norm_right
  refine .fun_sum fun j _ => .add (.fun_sum fun i _ =>
    Obil (OP ou j) (OP (ob i) i) (OP ou j)) ?_
  exact (Odot (OP ou j) (OP hu.norm_right j)).const_mul_left _

private lemma tr_O (h : Positive K g b L) (hx : x ∈ K)
    (dv : ∀ y ∈ K, DifferentiableAt ℝ v y)
    (hv : (fun y => v y + fderiv ℝ v y y) =O[𝓝[K] x] (fun y => y 0 • (u y, v y))) :
    (fun y => fderiv ℝ (dens v) y y + 2 * dens v y)
      =O[𝓝[K] x] (fun y => y 0 * (vec b u y 0 + dens v y)) := by
  have or' : (fun y => y 0 • (u y, v y)) =O[𝓝[K] x] (fun y => y 0 * val u v y) :=
    (isBigO_refl (fun y : V 4 => y 0) _).smul (isBigO_refl _ _).norm_right
  have ov : v =O[𝓝[K] x] val u v := isBigO_snd_prod.norm_right
  refine IsBigO.trans ?_ ((isBigO_refl (fun y : V 4 => y 0) _).mul (val_O h hx))
  simp_rw [sq, ← mul_assoc]
  refine (((Odot (hv.trans or') ov).const_mul_left 2).congr' ?_ .rfl)
  filter_upwards [self_mem_nhdsWithin] with y hy
  unfold dens
  rw [add_dotProduct, isBoundedBilinearMap_dotProduct.fderiv_comp_apply (dv y hy) (dv y hy) y,
    dotProduct_comm (v y) (fderiv ℝ v y y)]
  rarith

/-- Continuous vectors of zero flux through the cone have zero temporal
component at the tip, by comparing two opposite ruling limits. -/
private lemma tip_current {J : V 4 → V 4} (hj : ContinuousAt J 0)
    (hf : ∀ᶠ x in 𝓝 0, rad (sp x) = x 0 → nu x ⬝ᵥ J x = 0) : J 0 0 = 0 := by
  have ray (n : V 3) (hn : rad n = 1) : tx 1 (-n) ⬝ᵥ J 0 = 0 := by
    have ht : Tendsto (fun r => r • tx 1 n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => r • tx 1 n) := continuous_id'.smul continuous_const
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hl : Tendsto (fun r => tx 1 (-n) ⬝ᵥ J (r • tx 1 n))
        (𝓝[>] (0 : ℝ)) (𝓝 (tx 1 (-n) ⬝ᵥ J 0)) :=
      ((dotProductB (tx 1 (-n))).continuous.tendsto _).comp (hj.tendsto.comp ht)
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
    filter_upwards [ht.eventually hf, self_mem_nhdsWithin] with r hr hr'
    have h : rad (sp (r • tx 1 n)) = (r • tx 1 n) 0 := by
      simp [sp_smul, rad_smul, hn, abs_of_pos (mem_Ioi.mp hr')]
    have he : nu (r • tx 1 n) = r • tx 1 (-n) := by
      simp [nu, ← tx_smul]
    rw [he, smul_dotProduct] at hr
    exact ((smul_eq_zero.mp (hr h)).resolve_left (mem_Ioi.mp hr').ne').symm
  let n : V 3 := Pi.single 0 1
  have hn : rad n = 1 := by simp [n, rad]
  have a := ray n hn
  have b := ray (-n) (by simpa using hn)
  simp [dotProduct, Fin.sum_univ_succ] at a b
  linarith only [a, b]

private lemma vec_face {p : V 4}
    (h : ∀ j, ∑ i, p i • (b x i *ᵥ u x j) = 0) :
    p ⬝ᵥ vec b u x = 0 := by
  rw [dotProduct]
  simp_rw [vec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simpa only [bil, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero]
    using congrArg (u x j ⬝ᵥ ·) (h j)

private lemma tip_O {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (hf : DifferentiableAt ℝ f 0) (hz : f 0 = 0) : f =O[𝓝[cone] 0] (fun y => y 0) := by
  have h := hf.isBigO_sub.mono (nhdsWithin_le_nhds (s := cone))
  simp only [hz, sub_zero] at h
  refine h.trans (.of_norm_eventuallyLE ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (norm_cone hy).le

/-- Uniqueness for the coupled symmetric system. -/
public lemma zero (h : Positive K g b L) (hk : K ⊆ cone) (hc : Cut K g c)
    (du : ∀ y ∈ K, DifferentiableAt ℝ u y)
    (dv : ∀ y ∈ K, DifferentiableAt ℝ v y)
    (hu : ∀ x ∈ K,
      (fun y j => ∑ i, b y i *ᵥ pd i u y j)
        =O[𝓝[K] x] (fun y => (u y, v y)))
    (hv : ∀ x ∈ K,
      (fun y => v y + fderiv ℝ v y y)
        =O[𝓝[K] x] (fun y => y 0 • (u y, v y)))
    (hf : ∀ x ∈ K, 0 < c x → rad (sp x) = x 0 →
      ∀ j, ∑ i, nu x i • (b x i *ᵥ u x j) = 0)
    (hx : x ∈ K) (hp : 0 < c x) : u x = 0 ∧ v x = 0 := by
  have dj x hx := (div_vec h hx (du x hx)).1
  have face x hx hp hr := vec_face (hf x hx hp hr)
  suffices vec b u x 0 + dens v x = 0 by
    have e := val_le (u := u) (v := v) h hx
    simpa only [this, mul_zero, sq_nonpos_iff, val, norm_eq_zero, Prod.mk_eq_zero] using e
  refine mixed_zero hk hc dj (fun x hx => (dv x hx).dotProduct (dv x hx))
    ?_ (fun _ hx => ⟨Finset.sum_nonneg fun _ _ => nn h hx _, dotProduct_self_nonneg _⟩)
    face ?_ (fun x hx => ⟨div_O h hx du (hu x hx), tr_O h hx dv (hv x hx)⟩) x hx hp
  · intro h0 hp0
    have tj : vec b u 0 0 = 0 := by
      apply tip_current (dj _ h0).continuousAt
      filter_upwards [hc.cd.continuous.continuousAt.eventually (lt_mem_nhds hp0)] with y hp
      intro hy
      exact face y (cutoff_mem hc hy.le hp) hp hy
    have ou : u =O[𝓝[cone] 0] (fun y => y 0) := by
      apply tip_O (du _ h0)
      simpa [tj, sq_nonpos_iff] using (u_le (u := u) h h0)
    have ov : v =O[𝓝[cone] 0] (fun y => y 0) := by
      apply tip_O (dv _ h0)
      simpa using (hv _ h0).eq_zero_imp.self_of_nhdsWithin h0 (by simp)
    have ob := ((h.cd _ h0).continuousAt.isBigO_one ℝ).mono
      (nhdsWithin_le_nhds (s := cone))
    simp_rw [sq]
    exact ⟨Opi (fun i => .fun_sum fun j _ => Obil (OP ou j) (OP ob i) (OP ou j)), Odot ov ov⟩
  · intro y hy
    have : vec b u y = ∑ j, fun i => bil (b y i) (u y j) (u y j) := by
      ext; simp [vec]
    rw [this, map_sum]
    exact Finset.sum_nonpos fun j _ => hc.causal _ hy _ (h.causal y hy (u y j)) (nn h hy _)

end Positive

end Stress
end

/-!
## Dirac reduction of the form systems

Using a real four-dimensional representation of the Clifford algebra.
This puts all the needed systems in symmetric form with zero flux through
the cone. The equations in degrees one and three, in particular, already
have the curl-div coupling that exactly fits a Dirac equation.
-/

namespace Dirac

open _root_.Set _root_.Filter Asymptotics Forms Stress
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### The Majorana current -/

local notation "I" => Fin 4
local notation "M" => Mat 4 4

/-- Clifford multiplication by a covector in flat coordinates. -/
def γ (x : V 4) : M :=
  !![x 3, x 2, x 0 + x 1, 0;
     x 2, -x 3, 0, x 0 + x 1;
     x 1 - x 0, 0, -x 3, -x 2;
     0, x 1 - x 0, -x 2, x 3]

def S : M := γ ![-1, 0, 0, 0]

def q (v : V 4) : V 4 :=
  ![v ⬝ᵥ v,
    v 2 ^ 2 + v 3 ^ 2 - v 0 ^ 2 - v 1 ^ 2,
    2 * (v 0 * v 3 + v 1 * v 2),
    2 * (v 0 * v 2 - v 1 * v 3)]

lemma γ_action (x v : V 4) :
    γ x *ᵥ v =
      ![x 3 * v 0 + x 2 * v 1 + (x 0 + x 1) * v 2,
        x 2 * v 0 + -x 3 * v 1 + (x 0 + x 1) * v 3,
        (x 1 - x 0) * v 0 + -x 3 * v 2 + -x 2 * v 3,
        (x 1 - x 0) * v 1 + -x 2 * v 2 + x 3 * v 3] := by
  ext i; fin_cases i <;> simp [γ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma S_action (v : V 4) : S *ᵥ v = ![-v 2, -v 3, v 0, v 1] := by
  rw [S, γ_action]
  simp

lemma S_symm (x : V 4) : (S * γ x).IsSymm := by
  apply isSymm_iff_bil.mpr
  intro v w
  simp [bil, ← Matrix.mulVec_mulVec, S_action, γ_action, dotProduct, Fin.sum_univ_four]
  rarith

lemma q_pair (x v : V 4) : bil (S * γ x) v v = x ⬝ᵥ q v := by
  simp [bil, ← Matrix.mulVec_mulVec, S_action, γ_action, q, dotProduct, Fin.sum_univ_four]
  rarith

lemma q_time (v : V 4) : q v 0 = v ⬝ᵥ v := rfl

lemma q_null (v : V 4) : bil (eta 4) (q v) (q v) = 0 := by
  simp [bil_eta, q, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, sp_apply]
  rarith

lemma γ_anti (x y : V 4) :
    γ x * γ y + γ y * γ x = (2 * bil (eta 4) x y) • 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  generalize (Pi.single i 1 : V 4) = v
  simp [γ_action, bil_eta, dotProduct, Fin.sum_univ_three, sp_apply]
  ext j; fin_cases j <;> simp <;> rarith

lemma γ_cd : ContDiff ℝ 1 γ := by
  apply contDiff_matrix.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [γ] <;> fun_prop

def low (x : V 4) := |x 0| * (|x 0| - rad (sp x))

lemma low_cont : Continuous low :=
  (continuous_apply _).abs.mul ((continuous_apply _).abs.sub (continuous_rad.comp continuous_sp))

lemma low_pos {x : V 4} (h : bil (eta 4) x x < 0) : 0 < low x := by
  rw [bil_eta, ← rad_sq] at h
  have hl : rad (sp x) < |x 0| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by
    rarith [h, sq_abs (x 0)])
  exact mul_pos ((rad_nonneg _).trans_lt hl) (sub_pos.mpr hl)

lemma low_le (x v : V 4) : low x * (v ⬝ᵥ v) ≤ x 0 * (x ⬝ᵥ q v) := by
  have h := q_null v
  rw [bil_eta, ← rad_sq, q_time] at h
  have hr : rad (sp (q v)) = v ⬝ᵥ v := by
    apply (sq_eq_sq₀ (rad_nonneg _) (by rw [← rad_sq]; exact sq_nonneg _)).mp
    rarith [h]
  have hle := neg_le_abs (x 0 * (sp x ⬝ᵥ sp (q v)))
  rw [abs_mul] at hle
  replace hle := hle.trans (mul_le_mul_of_nonneg_left (abs_dotProduct_le ..) (abs_nonneg _))
  rw [hr] at hle
  have : x ⬝ᵥ q v = x 0 * (q v 0) + sp x ⬝ᵥ sp (q v) := by
    rw [dotProduct, Fin.sum_univ_succ]; rfl
  rw [this, q_time, low]
  rarith [hle, (sq_abs (x 0)) * (v ⬝ᵥ v)]

/-! ### Principal matrices -/

structure Clifford (g : M) (A : I → M) : Prop where
  sym : (g⁻¹).IsSymm
  det : g.det ≠ 0
  anti (i j) : A i * A j + A j * A i = (2 * g⁻¹ i j) • 1

variable {K : Set (V 4)} {g : V 4 → M} {c : V 4 → ℝ} {x : V 4}

structure Good (K : Set (V 4)) (g : V 4 → M) (Γ : V 4 → I → M) : Prop where
  base : EnergyBase K g
  cd x : x ∈ K → ContDiffAt ℝ 1 Γ x
  cont x : x ∈ K → ContinuousWithinAt g K x
  cliff x : x ∈ K → Clifford (g x) (Γ x)
  symmetrizer : ∃ P : V 4 → M, (∀ x ∈ K, ContinuousAt P x) ∧
    ∃ L, Positive K g (fun x i => P x * Γ x i) L

lemma good_exists (hb : EnergyBase K g) : ∃ Γ, Good K g Γ := by
  obtain ⟨θ, hθ⟩ := hb.frame
  let e (x) := (θ x)⁻¹
  let Γ x i := γ (e x i)
  let P x := e x 0 0 • S
  have inv x (hx : x ∈ K) : (g x)⁻¹ = pull (eta 4) (e x)ᵀ := by
    rw [(hθ x hx).2.2, inv_pull, inv_eta, pull, Matrix.transpose_transpose]
  have de x (hx : x ∈ K) (i : I) : ContDiffAt ℝ 1 (fun y => e y i) x :=
    contDiffAt_pi.mpr (contDiffAt_matrix.mp ((hθ x hx).1.matrix_inv (hθ x hx).2.1) i)
  have dg x hx i := γ_cd.contDiffAt.comp x (de x hx i)
  have dp x (hx : x ∈ K) : ContDiffAt ℝ 1 P x :=
    (contDiffAt_pi.mp (de x hx 0) 0).smul contDiffAt_const
  have form x i v : bil (P x * Γ x i) v v = e x 0 0 * ((e x) i ⬝ᵥ q v) := by
    rw [show P x = _ • S from rfl, smul_mul_assoc, smul_bil, q_pair]
  refine ⟨Γ, hb, fun x hx => contDiffAt_pi.mpr (dg x hx), ?_, ?_, P,
    fun x hx => (dp x hx).continuousAt, fun x => low (e x 0), ?_⟩
  · intro x hx
    exact (continuousAt_const.pull (hθ x hx).1.continuousAt).continuousWithinAt.congr_of_mem
      (fun y hy => (hθ y hy).2.2) hx
  · intro x hx
    constructor
    · rw [inv x hx]
      exact (isSymm_eta _).pull _
    · rw [(hθ x hx).2.2]
      exact pull_det_ne (lorentz_eta _).det_ne (hθ x hx).2.1
    · intro i j
      rw [inv x hx, pull_apply]
      exact γ_anti _ _
  constructor
  · exact fun x hx => contDiffAt_pi.mpr fun i => (dp x hx).matrix_mul (dg x hx i)
  · intro x _ i
    unfold P
    rw [smul_mul_assoc]
    exact (S_symm _).smul _
  · intro x _ v
    rw [form]
    exact low_le _ _
  · exact fun x hx => low_cont.continuousAt.comp (de x hx 0).continuousAt
  · intro x hx
    have ht := hb.time x hx
    rw [inv x hx, pull_apply] at ht
    exact low_pos ht
  · intro x hx v
    have : (fun i => bil (P x * Γ x i) v v) = e x 0 0 • ((θ x)⁻¹ *ᵥ q v) :=
      funext (fun i => form x i v)
    dsimp only
    rw [this, bil_smul_smul, (hθ x hx).2.2, bil_pull, Matrix.mulVec_mulVec,
      mat_mul_inv (hθ x hx).2.1, Matrix.one_mulVec, q_null, mul_zero]

/-! ### Criterion: reduction to Dirac systems

We allow an arbitrary finite family of Dirac fields. `Cert ... r f`
means the field `f` is controlled by such a family with Dirac sources
bounded by `r` (up to local constants). If we also control `r` back
by `f`, we can conclude `f` vanishes. The criterion is modular so
that we can combine fields of different form degrees.
-/

section

variable {Γ : V 4 → I → M} {ι R E F : Type}
  [NormedAddCommGroup R] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {r : V 4 → R}

def D (Γ : V 4 → I → M) (ψ : V 4 → M) (x : V 4) :=
  ∑ i, Γ x i * pd i ψ x

structure Field (K : Set (V 4)) (Γ : V 4 → I → M) (c : V 4 → ℝ)
    (r : V 4 → R) (ψ : V 4 → M) : Prop where
  diff x : x ∈ K → DifferentiableAt ℝ ψ x
  source x : x ∈ K → D Γ ψ =O[𝓝[K] x] r
  face x : x ∈ K → 0 < c x → rad (sp x) = x 0 →
    (∑ i, nu x i • Γ x i) * ψ x = 0

def Cert (K : Set (V 4)) (Γ : V 4 → I → M) (c : V 4 → ℝ)
    (r : V 4 → R) (f : V 4 → E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ψ : ι → V 4 → M),
    (∀ i, Field K Γ c r (ψ i)) ∧ ∀ x ∈ K, f =O[𝓝[K] x] (fun y i => ψ i y)

lemma Cert.prod {f : V 4 → E} {h : V 4 → F} (hf : Cert K Γ c r f) (hh : Cert K Γ c r h) :
    Cert K Γ c r (fun x => (f x, h x)) := by
  obtain ⟨α, _, p, hp, op⟩ := hf
  obtain ⟨β, _, q, hq, oq⟩ := hh
  refine ⟨α ⊕ β, inferInstance, Sum.elim p q, ?_, fun x hx => .prod_left ((op x hx).trans ?_)
    ((oq x hx).trans ?_)⟩
  · rintro (i | i)
    · exact hp i
    · exact hq i
  · exact Opi fun i => OP (isBigO_refl (fun y i => Sum.elim p q i y) _) (.inl i)
  · exact Opi fun i => OP (isBigO_refl (fun y i => Sum.elim p q i y) _) (.inr i)

lemma proj_deriv {h : V 4 → ι → F} [NormedSpace ℝ F]
    (dh : DifferentiableAt ℝ h x) (i : ι) (v : V 4) :
    fderiv ℝ (fun y => h y i) x v = fderiv ℝ h x v i := by rw [fderiv_apply dh]; rfl

lemma Cert.zero_with [Fintype ι] [NormedSpace ℝ R] (hg : Good K g Γ) (hc : Cut K g c)
    {f : V 4 → E} {w : V 4 → Form1 ι} (hf : Cert K Γ c r f)
    (hr : ∀ x ∈ K, r =O[𝓝[K] x] (fun y => (f y, w y)))
    (dw : ∀ x ∈ K, DifferentiableAt ℝ w x)
    (hw : ∀ x ∈ K, (fun y => w y + fderiv ℝ w y y) =O[𝓝[K] x] (fun y => ‖y‖ • r y))
    (hx : x ∈ K) (hp : 0 < c x) : r x = 0 := by
  obtain ⟨κ, _, ψ, hψ, ho⟩ := hf
  obtain ⟨P, hP, L, hL⟩ := hg.symmetrizer
  let u y (p : κ × I) := ψ p.1 y *ᵥ Pi.single p.2 1
  let v y (p : I × ι) := w y p.1 p.2
  have du y (hy : y ∈ K) : DifferentiableAt ℝ u y :=
    differentiableAt_pi.mpr fun p => ((hψ p.1).diff y hy).matrix_mulVec (differentiableAt_const _)
  have dw' y hy := differentiableAt_pi.mp (dw y hy)
  have dv y (hy : y ∈ K) : DifferentiableAt ℝ v y :=
    differentiableAt_pi.mpr fun p => differentiableAt_pi.mp (dw' y hy p.1) p.2
  have bound x (hx : x ∈ K) : r =O[𝓝[K] x] (fun y => (u y, v y)) := by
    refine (hr x hx).trans (.prod_left ((ho x hx).trans (.trans ?_ isBigO_fst_prod))
      (.trans ?_ isBigO_snd_prod))
    · refine Opi fun p => Omat fun i j => ?_
      have h := OP (OP (isBigO_refl u (𝓝[K] x)) (p, j)) i
      simpa only [u, Matrix.mulVec_single_one, Matrix.col_apply] using h
    · exact Opi fun i => Opi fun j => OP (isBigO_refl v _) (i, j)
  apply (bound x hx).eq_zero_imp.self_of_nhdsWithin hx
  refine Prod.mk_eq_zero.mpr (hL.zero hg.base.sub hc du dv ?_ ?_ ?_ hx hp)
  · intro x hx
    refine Opi fun p => IsBigO.trans ?_ (bound x hx)
    have hs : (fun y => D Γ (ψ p.1) y *ᵥ Pi.single p.2 1) =O[𝓝[K] x] r := by
      simp_rw [Matrix.mulVec_single_one]
      exact Opi fun i => OM ((hψ p.1).source x hx) i p.2
    have hb := ((hP x hx).isBigO_one ℝ).mono (nhdsWithin_le_nhds (s := K))
    refine (Omv_basis hb hs.norm_right).of_norm_right.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [D, Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pd_apply (du y hy)]
    unfold u
    rw [pd_matrix_mulVec ((hψ p.1).diff y hy) (differentiableAt_const _), pd_const,
      Matrix.mulVec_zero, add_zero]
    simp only [← Matrix.mulVec_mulVec]
  · intro x hx
    have ht : (fun y => ‖y‖) =O[𝓝[K] x] (fun y => y 0) := by
      apply IsBigO.of_norm_eventuallyLE
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← norm_cone (hg.base.sub hy), norm_norm]
    refine .trans ?_ (ht.smul (bound x hx))
    refine Opi fun p => (OP (OP (hw x hx) p.1) p.2).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, ← proj_deriv (dv y hy)]
    unfold v
    rw [proj_deriv (dw' y hy p.1), proj_deriv (dw y hy)]
  · intro x hx hp hn p
    have he := (hψ p.1).face x hx hp hn
    calc
      _ = P x *ᵥ ((∑ i, nu x i • Γ x i) *ᵥ u x p) := by
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sum,
          Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
      _ = _ := by
        unfold u
        rw [Matrix.mulVec_mulVec _ _ (ψ _ _), he, Matrix.zero_mulVec, Matrix.mulVec_zero]

lemma Cert.zero [NormedSpace ℝ R] (hg : Good K g Γ) (hc : Cut K g c)
    (h : Cert K Γ c r r) (hx : x ∈ K) (hp : 0 < c x) : r x = 0 :=
  h.zero_with (w := fun _ => (0 : Form1 Unit)) hg hc
    (fun _ _ => isBigO_fst_prod) (fun _ _ => differentiableAt_const _)
    (by intros; simp [isBigO_zero]) hx hp

end

/-! ### The form algebra

Recursive computations to avoid cumbersome expansions. The `ck` encode
forms by antisymmetrized Clifford multiplication: `c0` is the scalar
embedding and `c(k+1)` arises from `ck` by summing Clifford products over
one index and dividing by `k+1`.
-/

variable {ι : Type}

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def up (A : I → M) (L : E →ₗ[ℝ] M) : (I → E) →ₗ[ℝ] M where
  toFun v := ∑ i, A i * L (v i)
  map_add' v w := by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp only [Pi.smul_apply, map_smul, mul_smul_comm, RingHom.id_apply,
                                  Finset.smul_sum]

def c0 (p : ι) : Form0 ι →ₗ[ℝ] M where
  toFun v := v p • 1
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..

def c1 (A : I → M) (p : ι) := up A (c0 p)
def c2 (A : I → M) (p : ι) := (2 : ℝ)⁻¹ • up A (c1 A p)
def c3 (A : I → M) (p : ι) := (3 : ℝ)⁻¹ • up A (c2 A p)
def c4 (A : I → M) (p : ι) := (4 : ℝ)⁻¹ • up A (c3 A p)

lemma up_eq (A : I → M) (L : E →ₗ[ℝ] M) (v) : up A L v = ∑ i, A i * L (v i) := rfl

def tr (g : M) (v : I → I → E) := ∑ i, ∑ j, g⁻¹ i j • v i j
def flip (v : I → I → E) i j := v j i

def curl1 (v : I → Form1 ι) := v - flip v
def curl2 (v : I → Form2 ι) := v - (fun i => curl1 (flip v i))
def curl3 (v : I → Form3 ι) := v - (fun i => curl2 (flip v i))

variable {A : I → M} {g₀ : M}

lemma sum_flip (h : Clifford g₀ A) (L : E →ₗ[ℝ] M) (v : I → I → E) :
    up A (up A L) v + up A (up A L) (flip v) = (2 : ℝ) • L (tr g₀ v) := by
  simp only [up_eq, Finset.mul_sum, flip, tr, map_sum, map_smul, Finset.smul_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, ← mul_assoc, ← add_mul, h.anti, smul_mul_assoc,
    one_mul, smul_smul]

/-- Applying Clifford-Dirac to an encoded form produces exactly
curl and divergence (principal terms). We give the algebraic
computation here, with the derivative index prepended to the array. -/
lemma dir1 (h : Clifford g₀ A) (p : ι) (v : I → Form1 ι) :
    up A (c1 A p) v = c2 A p (curl1 v) + c0 p (tr g₀ v) := by
  rw [c2, LinearMap.smul_apply, curl1, map_sub, c1,
      show up A (up A (c0 p)) (flip v) = _ from eq_sub_of_add_eq' (sum_flip h (c0 p) v)]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rarith

lemma dir_step (h : Clifford g₀ A) (k : ℝ) (hk : k + 1 ≠ 0)
    (P : E →ₗ[ℝ] M) (Q : (I → E) →ₗ[ℝ] M) (R : (I → I → E) →ₗ[ℝ] M)
    (hq : ∀ z, up A P z = (k - 1) • Q z)
    (hr : ∀ z, up A Q z = k • R z)
    (v w : I → I → I → E)
    (halt : ∀ i j l, v i j l = -v i l j)
    (hc : ∀ i, up A Q (flip v i) = R (w i) + P (tr g₀ (flip v i))) :
    up A R v = (k+1)⁻¹ • up A R (v - w) + Q (tr g₀ v) := by
  have ht i : tr g₀ (flip v i) = -(tr g₀ v i) := by
    simp only [tr, flip, Finset.sum_apply, Pi.smul_apply, ← Finset.sum_neg_distrib, ← smul_neg]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => by rw [halt j i l]))
  have e₁ : up A (up A Q) (flip v) = up A R w - up A P (tr g₀ v) := by
    rw [up_eq, up_eq _ R, up_eq _ P]
    simp only [hc, ht, map_neg, ← sub_eq_add_neg, mul_sub, Finset.sum_sub_distrib]
  have e₂ : up A (up A Q) v = k • up A R v := by
    rw [up_eq, up_eq _ R]
    simp only [hr, mul_smul_comm, Finset.smul_sum]
  have e := sum_flip h Q v
  rw [e₁, hq, e₂] at e
  rw [← sub_eq_iff_eq_add, map_sub, eq_inv_smul_iff₀ hk]
  ext i j
  replace e := Matrix.ext_iff.mpr e i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
  rarith [e]

lemma up1 (p : ι) z : up A (c1 A p) z = (2 : ℝ) • c2 A p z := by
  rw [c2, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

lemma up2 (p : ι) z : up A (c2 A p) z = (3 : ℝ) • c3 A p z := by
  rw [c3, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

lemma dir2 (h : Clifford g₀ A) (p : ι) (v : I → Form2 ι) (halt : ∀ i, alt2 (v i)) :
    up A (c2 A p) v = c3 A p (curl2 v) + c1 A p (tr g₀ v) := by
  rw [c3, LinearMap.smul_apply, curl2, show (3 : ℝ) = 2+1 by norm_num]
  exact dir_step h _ (by norm_num) (c0 p) _ _ (by norm_num [c1]) (up1 _) _ _ halt
    (fun i => dir1 h p (flip v i))

lemma dir3 (h : Clifford g₀ A) (p : ι) (v : I → Form3 ι) (halt : ∀ i, alt3 (v i)) :
    up A (c3 A p) v = c4 A p (curl3 v) + c2 A p (tr g₀ v) := by
  rw [c4, LinearMap.smul_apply, curl3, show (4 : ℝ) = 3+1 by norm_num]
  exact dir_step h _ (by norm_num) (c1 A p) _ _
    (by rw [show (3 : ℝ) - 1 = 2 by norm_num]; exact up1 _) (up2 _) _ _
    (fun i => (halt i).1) (fun i => dir2 h _ (flip v i) fun j => (halt j).2 i)

/-! Interior multiplication also has an algebraic expression,
giving recursive recovery from the spinor. -/

def bracket (B : M) (s : ℝ) : M →ₗ[ℝ] M where
  toFun X := (2 : ℝ)⁻¹ • (B * X + s • (X * B))
  map_add' X Y := by rw [mul_add, add_mul, smul_add s, add_add_add_comm, smul_add]
  map_smul' r X := by
    rw [mul_smul_comm, smul_mul_assoc, smul_comm s, ← smul_add, smul_comm _ r]
    rfl

def lower (g : M) (A : I → M) (i : I) := ∑ j, g i j • A j

lemma lower_anti (h : Clifford g₀ A) (i j : I) :
    lower g₀ A i * A j + A j * lower g₀ A i = if i = j then (2 : ℝ) • (1 : M) else 0 := by
  calc
    _ = ∑ k, g₀ i k • (A k * A j + A j * A k) := by
      simp only [lower, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        smul_add, Finset.sum_add_distrib]
    _ = (g₀ * g₀⁻¹) i j • ((2 : ℝ) • (1 : M)) := by
      rw [Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h.anti, smul_smul, smul_smul, mul_comm 2, ← mul_assoc]
    _ = _ := by rw [mat_mul_inv h.det, Matrix.one_apply]; split <;> simp

lemma bracket_eq (B : M) (s : ℝ) (X : M) :
    bracket B s X = (2 : ℝ)⁻¹ • (B * X + s • (X * B)) := rfl

lemma bracket_up (h : Clifford g₀ A) (i : I) (s : ℝ) (L : E →ₗ[ℝ] M) (v) :
    bracket (lower g₀ A i) s (up A L v) =
      L (v i) - ∑ j, A j * bracket (lower g₀ A i) (-s) (L (v j)) := by
  rw [up_eq, map_sum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  conv_rhs => rw [show L (v i) = ∑ j, if i = j then L (v j) else 0 by simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bracket_eq, bracket_eq, mul_smul_comm, ← smul_add, mul_add, mul_smul_comm,
    neg_smul, ← mul_assoc (A j) (L (v j)), add_add_add_comm, add_neg_cancel, add_zero,
    ← mul_assoc, ← mul_assoc, ← add_mul, lower_anti h]
  split
  · rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  · rw [zero_mul, smul_zero]

lemma peel0 (B : M) (p : ι) (z) : bracket B (-1) (c0 p z) = 0 := by
  change bracket B (-1) (z p • 1) = _
  rw [map_smul, bracket_eq, neg_one_smul, mul_one, one_mul, add_neg_cancel, smul_zero, smul_zero]

lemma peel1 (h : Clifford g₀ A) (p : ι) z i :
    bracket (lower g₀ A i) 1 (c1 A p z) = c0 p (z i) := by
  simp [c1, bracket_up h, peel0]

lemma peel2 (h : Clifford g₀ A) (p : ι) {z} (halt : alt2 z) (i) :
    bracket (lower g₀ A i) (-1) (c2 A p z) = c1 A p (z i) := by
  have recu j : bracket (lower g₀ A i) 1 (c1 A p (z j)) = -c0 p (z i j) := by
    rw [peel1 h, halt j i, map_neg]
  rw [c2, LinearMap.smul_apply, map_smul, bracket_up h, neg_neg]
  simp only [recu, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [← up_eq, c1, inv_smul_eq_iff₀ (by norm_num), two_smul]

lemma peel3 (h : Clifford g₀ A) (p : ι) {z} (halt : alt3 z) (i) :
    bracket (lower g₀ A i) 1 (c3 A p z) = c2 A p (z i) := by
  have recu j : bracket (lower g₀ A i) (-1) (c2 A p (z j)) = -c1 A p (z i j) := by
    rw [peel2 h p (halt.2 _), halt.1 j i, map_neg]
  rw [c3, LinearMap.smul_apply, map_smul, bracket_up h]
  simp only [recu, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [← up_eq, up1, inv_smul_eq_iff₀ (by norm_num), show (3 : ℝ) = 1+2 by norm_num, add_smul,
    one_smul]

end

/-! ### Estimating lower order terms -/

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Reg (L : (I → M) → E →ₗ[ℝ] M) := ∀ v, ContDiff ℝ 1 (fun A => L A v)

lemma Reg.up {L : (I → M) → E →ₗ[ℝ] M} (h : Reg L) : Reg (fun A => up A (L A)) := by
  intro v
  simp only [up_eq]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ _ i).matrix_mul (h (v i))

lemma Reg.smul {L : (I → M) → E →ₗ[ℝ] M} (h : Reg L) (r : ℝ) : Reg (fun A => r • L A) :=
  fun v => contDiff_const.smul (h v)

lemma reg0 (p : ι) : Reg (fun _ => c0 p) := fun _ => contDiff_const
lemma reg1 (p : ι) : Reg (fun A => c1 A p) := (reg0 p).up
lemma reg2 (p : ι) : Reg (fun A => c2 A p) := (reg1 p).up.smul _
lemma reg3 (p : ι) : Reg (fun A => c3 A p) := (reg2 p).up.smul _
lemma reg4 (p : ι) : Reg (fun A => c4 A p) := (reg3 p).up.smul _

end

variable {Γ : V 4 → I → M} {R : Type} [NormedAddCommGroup R] {r : V 4 → R}

structure Main (K : Set (V 4)) (Γ : V 4 → I → M) (r : V 4 → R)
    (ψ S : V 4 → M) : Prop where
  diff x : x ∈ K → DifferentiableAt ℝ ψ x
  err x : x ∈ K → (fun y => D Γ ψ y - S y) =O[𝓝[K] x] r

lemma Main.sub {ψ φ S T : V 4 → M} (h : Main K Γ r ψ S) (k : Main K Γ r φ T) :
    Main K Γ r (fun y => ψ y - φ y) (fun y => S y - T y) := by
  refine ⟨fun x hx => (h.diff x hx).sub (k.diff x hx),
    fun x hx => ((h.err x hx).sub (k.err x hx)).congr' ?_ .rfl⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [D, pd_fun_sub (h.diff y hy) (k.diff y hy), mul_sub, Finset.sum_sub_distrib]
  exact sub_sub_sub_comm ..

lemma Main.field {ψ S : V 4 → M} (h : Main K Γ r ψ S)
    (hs : ∀ x ∈ K, S =O[𝓝[K] x] r)
    (hf : ∀ x ∈ K, 0 < c x → rad (sp x) = x 0 →
      (∑ i, nu x i • Γ x i) * ψ x = 0) : Field K Γ c r ψ :=
  ⟨h.diff, fun x hx => by simpa only [sub_add_cancel] using (h.err x hx).add (hs x hx), hf⟩

lemma Oleft {L f : V 4 → M} (hl : ContinuousWithinAt L K x)
    (hf : f =O[𝓝[K] x] r) : (fun y => L y * f y) =O[𝓝[K] x] r := by
  apply IsBigO.of_norm_right
  simpa only [one_mul] using Omm (hl.tendsto.isBigO_one ℝ) hf.norm_right

lemma Oright {L f : V 4 → M} (hl : ContinuousWithinAt L K x)
    (hf : f =O[𝓝[K] x] r) : (fun y => f y * L y) =O[𝓝[K] x] r := by
  apply IsBigO.of_norm_right
  simpa only [mul_one] using Omm hf.norm_right (hl.tendsto.isBigO_one ℝ)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}

lemma Oapp {L : V 4 → E →L[ℝ] M} (hl : ContinuousAt L x)
    (hf : f =O[𝓝[K] x] r) : (fun y => L y (f y)) =O[𝓝[K] x] r := by
  have ob := ((hl.isBigO_one ℝ).mono (nhdsWithin_le_nhds (s := K))).norm_left.mul
    hf.norm_left.norm_right
  simp only [one_mul] at ob
  exact (IsBigO.of_norm_le (fun _ => ContinuousLinearMap.le_opNorm ..)).trans ob.of_norm_right

variable [FiniteDimensional ℝ E] {L : (I → M) → E →ₗ[ℝ] M}

lemma Reg.cd (h : Reg L) : ContDiff ℝ 1 (fun A => (L A).toContinuousLinearMap) :=
  contDiff_clm_apply_iff.mpr h

lemma Reg.bound (h : Reg L) (hg : Good K g Γ) (hx : x ∈ K) (hf : f =O[𝓝[K] x] r) :
    (fun y => L (Γ y) (f y)) =O[𝓝[K] x] r :=
  Oapp (h.cd.contDiffAt.comp x (hg.cd x hx)).continuousAt hf

lemma Reg.main (h : Reg L) (hg : Good K g Γ)
    (df : ∀ x ∈ K, DifferentiableAt ℝ f x) (hf : ∀ x ∈ K, f =O[𝓝[K] x] r) :
    Main K Γ r (fun x => L (Γ x) (f x))
      (fun x => Dirac.up (Γ x) (L (Γ x)) (fun i => pd i f x)) := by
  let C y := (L (Γ y)).toContinuousLinearMap
  have hc y (hy : y ∈ K) : ContDiffAt ℝ 1 C y := h.cd.contDiffAt.comp y (hg.cd y hy)
  have hd y hy := (hc y hy).differentiableAt one_ne_zero
  refine ⟨fun x hx => (hd x hx).clm_apply (df x hx), fun x hx => ?_⟩
  change (fun y => D Γ (fun z => C z (f z)) y -
    ∑ i, Γ y i * C y (pd i f y)) =O[_] r
  have ob : (fun y => ∑ i, Γ y i * pd i C y (f y)) =O[𝓝[K] x] r :=
    .fun_sum fun i _ => Oleft
      (contDiffAt_pi.mp (hg.cd x hx) i).continuousAt.continuousWithinAt
      (Oapp ((hc x hx).pd i (m := 0) (by simp)).continuousAt (hf x hx))
  refine ob.congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [D, pd_clm_apply (hd y hy) (df y hy), mul_add, Finset.sum_add_distrib,
    add_sub_cancel_right]

end

/-! ### Recovery estimates -/

lemma Opeel (hg : Good K g Γ) (hx : x ∈ K) {f : V 4 → M} (hf : f =O[𝓝[K] x] r)
    (i : I) (s : ℝ) :
    (fun y => bracket (lower (g y) (Γ y) i) s (f y)) =O[𝓝[K] x] r := by
  have hc : ContinuousWithinAt (fun y => lower (g y) (Γ y) i) K x :=
    tendsto_finsetSum _ fun j _ => ((hg.cont x hx).matrix_elem i j).smul
      (contDiffAt_pi.mp (hg.cd x hx) j).continuousAt.continuousWithinAt
  exact ((Oleft hc hf).add ((Oright hc hf).const_smul_left s)).const_smul_left (2 : ℝ)⁻¹

variable [Fintype ι]

lemma recover0 {z : V 4 → Form0 ι}
    (h : ∀ p, (fun y => c0 p (z y)) =O[𝓝[K] x] r) : z =O[𝓝[K] x] r := by
  refine Opi fun p => ?_
  have ho : (fun y => (z y p • (1 : M)) 0 0) =O[𝓝[K] x] r := OM (h p) 0 0
  simpa using ho

lemma recover1 (hg : Good K g Γ) (hx : x ∈ K) {z : V 4 → Form1 ι}
    (h : ∀ p, (fun y => c1 (Γ y) p (z y)) =O[𝓝[K] x] r) : z =O[𝓝[K] x] r := by
  refine Opi fun i => recover0 fun p => (Opeel hg hx (h p) i 1).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact peel1 (hg.cliff y hy) ..

lemma recover2 (hg : Good K g Γ) (hx : x ∈ K) {z : V 4 → Form2 ι}
    (ha : ∀ y ∈ K, alt2 (z y)) (w : V 4 → Form0 ι)
    (h : ∀ p, (fun y => c2 (Γ y) p (z y) - c0 p (w y)) =O[𝓝[K] x] r) :
    z =O[𝓝[K] x] r := by
  refine Opi fun i => recover1 hg hx fun p => (Opeel hg hx (h p) i (-1)).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [map_sub, peel2 (hg.cliff y hy) p (ha y hy), peel0, sub_zero]

lemma recover3 (hg : Good K g Γ) (hx : x ∈ K) {z : V 4 → Form3 ι} {w : V 4 → Form1 ι}
    (ha : ∀ y ∈ K, alt3 (z y))
    (h : ∀ p, (fun y => c3 (Γ y) p (z y) - c1 (Γ y) p (w y)) =O[𝓝[K] x] r) :
    (fun y => (w y, z y)) =O[𝓝[K] x] r := by
  have hz : z =O[𝓝[K] x] r := by
    refine Opi fun i => recover2 hg hx (fun y hy => (ha y hy).2 i) (fun y => w y i)
      fun p => (Opeel hg hx (h p) i 1).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [map_sub, peel3 (hg.cliff y hy) p (ha y hy), peel1 (hg.cliff y hy)]
  refine .prod_left (recover1 hg hx fun p => ?_) hz
  simpa only [sub_sub_cancel] using ((reg3 p).bound hg hx hz).sub (h p)

/-! ### Applying the criterion -/

variable {u : V 4 → Form0 ι} {l a : V 4 → Form1 ι}
  {f : V 4 → Form2 ι} {m : V 4 → Form3 ι}

lemma pd_swap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → I → I → E} (df : DifferentiableAt ℝ f x)
    (h : ∀ᶠ y in 𝓝 x, ∀ i j, f y i j = -f y j i) (k i j) :
    pd k f x i j = -pd k f x j i := by
  have e : (fun y => f y i j) =ᶠ[𝓝 x] fun y => -f y j i := h.mono fun y hy => hy i j
  have d := (e.pd k).eq_of_nhds
  rwa [pd_fun_neg, pd_apply (differentiableAt_pi.mp df i),
       pd_apply (differentiableAt_pi.mp df j), pd_apply df, pd_apply df] at d

lemma pd_alt3 (dm : DifferentiableAt ℝ m x) (h : ∀ᶠ y in 𝓝 x, alt3 (m y)) (k) :
    alt3 (pd k m x) := by
  refine ⟨pd_swap dm (h.mono fun _ hy => hy.1) k, fun i => ?_⟩
  rw [← pd_apply dm]
  exact pd_swap (differentiableAt_pi.mp dm i) (h.mono fun _ hy => hy.2 i) k

omit [Fintype ι] in
lemma curl_d2 (h : ∀ i, alt2 (pd i f x)) :
    curl2 (fun i => pd i f x) = d2 f x := by
  funext i j k
  simp only [curl2, curl1, flip, d2, Pi.sub_apply]
  rw [h j i k]
  abel

omit [Fintype ι] in
lemma curl_d3 : curl3 (fun i => pd i m x) = d3 m x := by
  funext i j k l
  simp only [curl3, curl2, curl1, flip, d3, Pi.sub_apply]
  abel

lemma maxwell_cert (hg : Good K g Γ) (df : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hf : ∀ x ∈ K, f =O[𝓝[K] x] r)
    (ha : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, alt2 (f y))
    (hc : ∀ x ∈ K, d2 f =O[𝓝[K] x] r)
    (hd : ∀ x ∈ K, div2 g f =O[𝓝[K] x] r)
    (hb : ∀ x ∈ K, rad (sp x) = x 0 → f x = 0) : Cert K Γ c r f := by
  let ψ p x := c2 (Γ x) p (f x)
  refine ⟨ι, inferInstance, ψ, fun p => ((reg2 p).main hg df hf).field ?_ ?_, fun x hx => ?_⟩
  · intro x hx
    refine (((reg3 p).bound hg hx (hc x hx)).add ((reg1 p).bound hg hx (hd x hx))).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := pd_swap (df y hy) (ha y hy)
    rw [dir2 (hg.cliff y hy) _ _ h, curl_d2 h]
    rfl
  · intro x hx _ hn
    rw [hb x hx hn, map_zero, mul_zero]
  · refine recover2 hg hx (fun y hy => (ha y hy).self_of_nhds) (fun _ => 0) fun p => ?_
    simp only [map_zero, sub_zero]
    exact OP (isBigO_refl (fun y p => ψ p y) _) p

lemma radial_zero (hb : EnergyBase K g) (hc : Cut K g c) (h : RadialBounds K g f a)
    (hx : x ∈ K) (hp : 0 < c x) : f x = 0 ∧ a x = 0 := by
  obtain ⟨Γ, hg⟩ := good_exists hb
  have hf : Cert K Γ c (fun y => (f y, a y)) f :=
    maxwell_cert hg h.df (fun _ _ => isBigO_fst_prod) h.af h.curl h.div h.boundary
  exact Prod.mk_eq_zero.mp
    (hf.zero_with hg hc (fun _ _ => isBigO_refl _ _) h.da h.transport hx hp)

lemma odd_cert (hg : Good K g Γ) (h : FormBounds K g f l m) :
    Cert K Γ c (fun y => (f y, l y, m y)) (fun y => (l y, m y)) := by
  let ψ p y := c3 (Γ y) p (m y) - c1 (Γ y) p (l y)
  refine ⟨ι, inferInstance, ψ, fun p => ?_, fun x hx =>
    recover3 hg hx (fun y hy => (h.am y hy).self_of_nhds)
      (fun p => OP (isBigO_refl (fun y p => ψ p y) _) p)⟩
  refine Main.field (((reg3 p).main hg h.dm (fun _ _ => isBigO_snd_prod.prod_left_snd)).sub
      ((reg1 p).main hg h.dl (fun _ _ => isBigO_snd_prod.prod_left_fst))) ?_ ?_
  · intro x hx
    refine ((((reg4 p).bound hg hx (h.curlM x hx)).add
      ((reg2 p).bound hg hx (h.divM x hx))).sub ((reg0 p).bound hg hx (h.divL x hx))).congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [dir3 (hg.cliff y hy) _ _ (pd_alt3 (h.dm y hy) (h.am y hy)),
        dir1 (hg.cliff y hy), curl_d3, map_sub, ← add_sub_assoc, sub_sub]
    rfl
  · intro x hx _ hn
    obtain ⟨_, hl, hm⟩ := h.boundary x hx hn
    unfold ψ
    rw [hm, hl, map_zero, map_zero, sub_self, mul_zero]

lemma forms_zero (hb : EnergyBase K g) (hc : Cut K g c) (h : FormBounds K g f l m)
    (hx : x ∈ K) (hp : 0 < c x) : f x = 0 ∧ l x = 0 ∧ m x = 0 := by
  obtain ⟨Γ, hg⟩ := good_exists hb
  have hf : Cert K Γ c (fun y => (f y, l y, m y)) f :=
    maxwell_cert hg h.df (fun _ _ => isBigO_fst_prod) h.af h.curlF h.divF
      fun y hy hn => (h.boundary y hy hn).1
  simpa only [Prod.mk_eq_zero] using (hf.prod (odd_cert hg h)).zero hg hc hx hp

/-! ### Wave boundary data

Here we need only prescribe zero for the undifferentiated field:
on the cone the 1-form coincides with the differential, so is
conormal. Clifford squaring then gives the boundary equation.
-/

lemma wave_normal (hc : Cut K g c) (h : WaveBounds K g u l)
    (hx : x ∈ K) (hp : 0 < c x) (hn : rad (sp x) = x 0) (ht : x 0 ≠ 0) :
    ∃ v, ∀ i, l x i = nu x i • v := by
  have hl i : pd i u x = l x i :=
    sub_eq_zero.mp ((h.grad x hx i).eq_zero_imp.self_of_nhdsWithin hx (h.boundary x hx hn))
  let Y (y : V 3) := tx (rad y) y
  have e : Y (sp x) = x := by simp [Y, hn]
  have hs : sp x ≠ 0 := by
    intro hz
    apply ht
    rw [← hn, hz, rad_zero]
  have dY : DifferentiableAt ℝ Y (sp x) := (differentiableAt_rad hs).tx differentiableAt_id
  have pos : 0 < (c ∘ Y) (sp x) := by rwa [Function.comp_apply, e]
  have zero : u ∘ Y =ᶠ[𝓝 (sp x)] fun _ => 0 := by
    have d := hc.cd.continuous.continuousAt.comp dY.continuousAt
    filter_upwards [d.eventually (lt_mem_nhds pos)] with y hy
    have he : rad (sp (Y y)) = (Y y) 0 := by simp [Y]
    exact h.boundary _ (cutoff_mem hc he.le hy) he
  refine ⟨(x 0)⁻¹ • pd 0 u x, ?_⟩
  intro i
  rw [← hl, nu]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [tx_zero, smul_smul, mul_inv_cancel₀ ht, one_smul]
  · have hz := (zero.pd j).eq_of_nhds
    have hj : pd j Y (sp x) =
        (sp x j * (x 0)⁻¹) • Pi.single 0 1 + Pi.single j.succ 1 := by
      change pd j (fun y => tx (rad y) (id y)) _ = _
      rw [pd_tx (differentiableAt_rad hs) differentiableAt_id, pd_id, pd,
        fderiv_rad hs, ← tx_single_zero, ← tx_single_succ, ← tx_smul, ← tx_add]
      simp [dir, hn, mul_comm]
    have du : DifferentiableAt ℝ u (Y (sp x)) := by rw [e]; exact h.du x hx
    rw [pd_const, pd_comp du dY, hj, e, map_add, map_smul] at hz
    rw [tx_succ, Pi.neg_apply, smul_smul, neg_mul, neg_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)

omit [Fintype ι] in
lemma Clifford.face {g₀ : M} {A : I → M} (h : Clifford g₀ A) {n : V 4}
    (hn : bil g₀⁻¹ n n = 0) (p : ι) (z : Form1 ι)
    (hz : ∃ v, ∀ i, z i = n i • v) :
    (∑ i, n i • A i) * c1 A p z = 0 := by
  let t i := n i • z
  obtain ⟨v, hv⟩ := hz
  have hc : curl1 t = 0 := by
    rw [curl1, sub_eq_zero]
    funext i j; change n i • z j = n j • z i
    rw [hv, hv, smul_comm]
  have hd : tr g₀ t = 0 := by
    calc
      _ = bil g₀⁻¹ n n • v := by
        simp only [tr, t, Pi.smul_apply, hv, smul_smul, bil, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          by rw [mul_left_comm]
      _ = 0 := by rw [hn, zero_smul]
  calc
    _ = up A (c1 A p) t := by
      simp only [Finset.sum_mul, smul_mul_assoc, up_eq, t, map_smul, mul_smul_comm]
    _ = 0 := by rw [dir1 h, hc, hd, map_zero, map_zero, add_zero]

lemma wave_zero (hb : EnergyBase K g) (hc : Cut K g c) (h : WaveBounds K g u l)
    (hx : x ∈ K) (hp : 0 < c x) : u x = 0 ∧ l x = 0 := by
  obtain ⟨Γ, hg⟩ := good_exists hb
  have hu : Cert K Γ c (fun y => (u y, l y)) u := by
    refine ⟨ι, inferInstance, fun p y => c0 p (u y), fun p =>
        ((reg0 p).main hg h.du (fun _ _ => isBigO_fst_prod)).field ?_ ?_,
      fun _ _ => recover0 fun p => OP (isBigO_refl (fun y p => c0 p (u y)) _) p⟩
    · intro y hy
      apply (reg1 p).bound hg hy
      refine Opi fun i => ?_
      simpa only [sub_add_cancel] using ((h.grad y hy i).trans isBigO_fst_prod).add
        (OP (show l =O[𝓝[K] y] (fun z => (u z, l z)) from isBigO_snd_prod) i)
    · intro y hy _ hn
      rw [h.boundary y hy hn, map_zero, mul_zero]
  have hl : Cert K Γ c (fun y => (u y, l y)) l := by
    refine ⟨ι, inferInstance, fun p y => c1 (Γ y) p (l y), fun p =>
        ((reg1 p).main hg h.dp (fun _ _ => isBigO_snd_prod)).field ?_ ?_,
      fun y hy => recover1 hg hy fun p => OP (isBigO_refl (fun y p => c1 (Γ y) p (l y)) _) p⟩
    · intro y hy
      refine (((reg2 p).bound hg hy (h.curl y hy)).add
        ((reg0 p).bound hg hy (h.div y hy))).congr' ?_ .rfl
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (dir1 (hg.cliff z hz) _ _).symm
    · intro y hy hp hn
      by_cases ht : y 0 = 0
      · have hz : y = 0 := norm_eq_zero.mp ((norm_cone (hb.sub hy)).trans ht)
        simp [hz, nu]
      · exact (hg.cliff y hy).face (hb.char y hy hn) p _ (wave_normal hc h hy hp hn ht)
  exact Prod.mk_eq_zero.mp ((hu.prod hl).zero hg hc hx hp)

public theorem energy : EnergyAPI where
  wave hb hc := fun h _ => wave_zero hb hc h
  forms hb hc := fun h _ => forms_zero hb hc h
  radial hb hc := fun h _ => radial_zero hb hc h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Dirac.energy

end Dirac

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
