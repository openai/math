module

public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.VectorCalculus.SmoothIntegrand.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.Analysis.Harmonic.SolidHarmonic.HarmProof.Bounds

/-! # Turning an exterior harmonic function inside out

For a harmonic function on the exterior, decaying at least quadratically,
the Kelvin transform (defined at zero to be zero) is harmonic on the
whole ball. We show this directly by a Newtonian representation,
without needing a separate removability result.

Used below to extract the exterior jets (after a scalar reduction).
The quantitative version uses the maximum principle on the inverted
ball, so the Taylor tail only costs the bound on a shell.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Harmonic

noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Set
open scoped Topology ContDiff NormEstimates.FastNormed FastVector SolidHarmonic.FastRealJet

namespace SolidHarmonic

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem kernel_formula (x : R3) :
    newtonKernel 0 x = (4 * Real.pi * ‖x‖)⁻¹ := by simp [newtonKernel]

variable [CompleteSpace E]

public theorem IsHarmonicOn.zero_of_decay [HarmTheory] {f : R3 → E} (hf : IsHarmonicOn f univ)
    (hd : Tendsto f (cobounded R3) (𝓝 0)) : f = 0 := by
  funext x
  by_cases hx : f x = 0
  · exact hx
  have hm := continuousOn_univ.mp hf.analytic.continuousOn
  obtain ⟨_, hb⟩ := hm.norm.exists_forall_ge' x (by
    rw [← cobounded_eq_cocompact]
    exact hd.norm (ge_mem_nhds (by simpa using norm_pos_iff.mpr hx)))
  exact tendsto_nhds_unique (tendsto_const_nhds.congr (hf.liouville hb x)) hd

public theorem IsHarmonicAt.kernel [KernelTheory] {x} (hx : x ≠ 0) :
    IsHarmonicAt (newtonKernel 0) x := by
  constructor
  · exact (newtonKernel_bound.smooth 0 hx).of_le (by decide)
  · filter_upwards [eventually_ne_nhds hx] with y hy
    simpa [newtonError, hy] using congrFun (newtonError_zero (L := 0) le_rfl) y

/-- Newton representation under decay. Take a large cutoff radius:
it doesn't affect convolution with the compact source, and on the
annulus supporting the kernel error term we see only the tail. -/
public theorem newtonianPotential_coordLaplacian_of_decay [KernelTheory] {f : R3 → E}
    (hf : ContDiff ℝ 2 f) (hl : HasCompactSupport (coordLaplacian f))
    (hd : Tendsto f (cobounded R3) (𝓝 0)) :
    newtonianPotential 0 (coordLaplacian f) = -f := by
  funext x
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hC := newtonC_pos
  have h : Bornology.IsBounded {y | ‖f y‖ ≤ ε / newtonC}ᶜ :=
    isBounded_compl_iff.mpr (hd.norm (ge_mem_nhds (by simpa using div_pos he hC)))
  obtain ⟨R, hR, hs⟩ := (hl.isCompact.isBounded.union h).subset_ball_lt 0 x
  simp only [ball, dist_comm _ x, dist_eq_norm] at hs
  obtain ⟨L, hL, rfl⟩ : ∃ L : ℝ, 0 < L ∧ R = L / 4 :=
    ⟨R * 4, by positivity, by ring⟩
  have hk : newtonianPotential 0 (coordLaplacian f) x =
    newtonianPotential L (coordLaplacian f) x := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : coordLaplacian f y = 0
    · simp [hy]
    simp [newtonKernel_bound.near (.inr (hs (.inl (subset_closure hy))))]
  rw [hk, newtonianPotential_coordLaplacian hf (.inl hL), Pi.add_apply, add_sub_cancel_left,
    zero_add, ← mul_div_cancel₀ ε hC.ne']
  exact (newtonErrorOp_annulus hf.continuous hL _ 0 (by positivity)
    (fun y hy => not_not.mp (fun hn => hy.1.not_gt (hs (.inr hn))))).norm_le

end

namespace Kelvin

/-- Newton representation after cutting off the unknown near the origin. -/
theorem representation [HarmTheory] [KernelTheory]
    {f : R3 → ℝ} (hf : IsHarmonicOn f {x | 1 < ‖x‖}) (hd : Tendsto f (cobounded R3) (𝓝 0))
    {R : ℝ} (hR : 1 < R) :
    ∃ g : R3 → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, g y ≠ 0 → 1 ≤ ‖y‖ ∧ ‖y‖ ≤ R) ∧
      ∀ x, R < ‖x‖ → newtonianPotential 0 g x = -f x := by
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hr₀ := one_pos.trans hr
  let b : ContDiffBump (0 : R3) := ⟨r, R, hr₀, hrR⟩
  let u := fun x => (1 - b x) * f x
  have h0 {x : R3} (hx : ‖x‖ < r) : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hx)] with y hy
    simp [u, hy]
  have h1 {x : R3} (hx : R < ‖x‖) : u x = f x := by
    have he : b x = 0 := b.zero_of_le_dist (by simpa using hx.le)
    simp [u, he]
  have hu : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge ‖x‖ r with hx | hx
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 hx)
    · exact (contDiffAt_const.sub b.contDiff.contDiffAt).mul
        (hf _ (hr.trans_le hx)).contDiffAt
  have hs (x : R3) (hx : coordLaplacian u x ≠ 0) : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
    constructor
    · by_contra! h
      exact hx (((IsHarmonicAt.const _ _).congr (h0 (h.trans hr))).coordLaplacian_zero)
    · by_contra! h
      refine hx (((hf x (hR.trans h)).congr ?_).coordLaplacian_zero)
      exact (continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono fun _ => h1
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    (f := coordLaplacian u) (fun x hx => mem_closedBall_zero_iff.mpr (hs x hx).2)
  have hd' : Tendsto u (cobounded R3) (𝓝 0) := hd.congr'
    ((tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R)).mono fun _ h => (h1 h).symm)
  refine ⟨coordLaplacian u, contDiff_coordLaplacian hu (by decide), hs, fun x hx => ?_⟩
  rw [newtonianPotential_coordLaplacian_of_decay (hu.of_le (by decide)) hc hd', Pi.neg_apply, h1 hx]

open EuclideanGeometry

def invert (x : R3) : R3 := ‖x‖⁻¹ ^ 2 • x
theorem invert_eq (x : R3) : invert x = inversion 0 1 x := by simp [invert, inversion]

theorem invert_norm (x : R3) : ‖invert x‖ = ‖x‖⁻¹ := by
  rw [invert_eq, ← dist_zero_right, dist_inversion_center]
  simp

theorem invert_invol (x : R3) : invert (invert x) = x := by
  rw [invert_eq, invert_eq, inversion_inversion _ one_ne_zero]

def transform (f : R3 → ℝ) (x : R3) : ℝ := ‖x‖⁻¹ * f (invert x)

theorem transform_invol (f : R3 → ℝ) {x} (hx : x ≠ 0) :
    transform (transform f) x = f x := by
  rw [transform, transform, invert_norm, inv_inv, invert_invol, inv_mul_cancel_left₀]
  exact norm_ne_zero_iff.mpr hx

theorem kernel_symm {x y : R3} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖⁻¹ * newtonKernel 0 (invert x - y) = newtonKernel 0 (x - invert y) * ‖y‖⁻¹ := by
  rw [kernel_formula, kernel_formula, ← mul_inv, ← mul_inv, mul_comm ‖x‖,
    mul_assoc, mul_assoc (4 * Real.pi) _ ‖y‖]
  rw [invert_eq, invert_eq, ← dist_eq_norm, ← dist_eq_norm, ← dist_zero_right x,
    dist_inversion_mul_dist_center_eq hx hy, dist_zero_right]

theorem integral_harm {f : R3 → R3 → ℝ} {K s : Set R3}
    (hK : IsCompact K) (hs : IsOpen s)
    (h : ∀ y ∈ K, IsHarmonicOn (f y) s)
    (hc : ∀ p ∈ K ×ˢ s, ContDiffAt ℝ 2 (Function.uncurry f) p) :
    IsHarmonicOn (fun x => ∫ y in K, f y x) s := by
  have hi : SmoothIntegrand 2 f (volume.restrict K) s :=
    (cxOn_of_contDiffAt hc).smoothIntegrand (by decide) hK hs
  intro x hx
  refine ⟨hi.contDiffAt hx, ?_⟩
  filter_upwards [hs.mem_nhds hx] with z hz
  unfold coordLaplacian
  change ∑ i, iteratedPartialDeriv [i, i] (fun x => ∫ y in K, f y x) z = 0
  simp_rw [fun i => SmoothIntegrand.iteratedPartialDeriv_integral hi hz [i, i] le_rfl]
  rw [← integral_finsetSum _
    (fun i _ => (SmoothIntegrand.dom_iteratedPartialDeriv hi [i, i] le_rfl).integrable hz)]
  exact integral_eq_zero_of_ae ((ae_restrict_mem hK.measurableSet).mono fun y hy =>
    (h y hy z hz).coordLaplacian_zero)

open Asymptotics

variable {f : R3 → ℝ}

theorem tendsto_transform
    (hd : f =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ 2)) :
    Tendsto (transform f) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto invert (𝓝[≠] 0) (cobounded R3) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp_rw [invert_norm]
    exact tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have ho : transform f =O[𝓝[≠] 0] (fun x => ‖x‖) := by
    refine (isBigO_refl (fun x : R3 => ‖x‖⁻¹) _ |>.mul (hd.comp_tendsto ht)).congr' ?_ ?_
    · rfl
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx₀ := norm_ne_zero_iff.mpr (show x ≠ 0 from hx)
      rw [Function.comp_apply, invert_norm, inv_inv, sq, inv_mul_cancel_left₀ hx₀]
  exact ho.trans_tendsto (tendsto_norm_nhdsNE_zero.mono_right nhdsWithin_le_nhds)

variable [HarmTheory] [KernelTheory]

/-- Invert the Newton representation outside radius R > 1; invariance
of the kernel gives harmonicity across zero, recovering the value
at zero by continuity. -/
theorem harm_transform_local (hf : IsHarmonicOn f {x | 1 < ‖x‖})
    (hd : f =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ 2)) {R} (hR : 1 < R) :
    IsHarmonicOn (transform f) (ball 0 R⁻¹) := by
  have ht : Tendsto f (cobounded R3) (𝓝 0) := by
    apply hd.trans_tendsto
    simpa using (tendsto_norm_cobounded_atTop (E := R3)).inv_tendsto_atTop.pow 2
  obtain ⟨g, hg, hs, hrep⟩ := representation hf ht hR
  let K := {y : R3 | 1 ≤ ‖y‖} ∩ closedBall 0 R
  let w := fun y x => -(‖y‖⁻¹ * g y) * newtonKernel 0 (-invert y + x)
  let U := ball (0 : R3) R⁻¹
  have hR₀ := one_pos.trans hR
  have hU : IsOpen U := isOpen_ball
  have h0 : (0 : R3) ∈ U := mem_ball_self (by positivity)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hy₀ {y : R3} (hy : y ∈ K) : y ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hy.1)
  have hne {y x} (hy : y ∈ K) (hx : x ∈ U) : -invert y + x ≠ 0 := by
    rw [Ne, neg_add_eq_zero]
    apply ne_of_apply_ne norm
    rw [invert_norm]
    exact ((mem_ball_zero_iff.mp hx).trans_le
      (inv_anti₀ (norm_pos_iff.mpr (hy₀ hy)) (mem_closedBall_zero_iff.mp hy.2))).ne'
  have hi : IsHarmonicOn (fun x => ∫ y in K, w y x) U := by
    apply integral_harm hK hU
    · intro y hy x hx
      exact (IsHarmonicAt.kernel (hne hy hx)).comp_add_left.smul _
    · rintro p ⟨hp, hx⟩
      have hf' : ContDiffAt ℝ 2 (Prod.fst : R3 × R3 → R3) p := contDiffAt_fst
      have hin := (hf'.norm ℝ (hy₀ hp)).inv (norm_ne_zero_iff.mpr (hy₀ hp))
      have hv : ContDiffAt ℝ 2 (fun q : R3 × R3 => invert q.1) p :=
        (hin.pow 2).smul hf'
      exact (hin.mul (((hg.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt).comp p hf')).neg.mul
        ((IsHarmonicAt.kernel (hne hp hx)).cd2.comp
          (g := newtonKernel 0) p (hv.neg.add contDiffAt_snd))
  have he (x) (hx : x ∈ U) (hx₀ : x ≠ 0) :
      transform f x = ∫ y in K, w y x := by
    have hb : R < ‖invert x‖ := by
      rw [invert_norm]
      exact (lt_inv_comm₀ hR₀ (norm_pos_iff.mpr hx₀)).mpr (mem_ball_zero_iff.mp hx)
    have hk : Function.support g ⊆ K := fun y hy =>
      ⟨(hs y hy).1, mem_closedBall_zero_iff.mpr (hs y hy).2⟩
    rw [transform, ← neg_neg (f (invert x)), ← hrep _ hb, mul_neg,
      newtonianPotential, ← integral_const_mul]
    rw [← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
    · apply setIntegral_congr_fun hK.measurableSet
      intro y hy
      dsimp only
      rw [smul_eq_mul, ← mul_assoc, kernel_symm hx₀ (hy₀ hy)]
      unfold w
      rw [sub_eq_neg_add]
      ring
    · intro y hy
      have h : g y = 0 := not_not.mp (fun h => hy (hk h))
      simp [h]
  have hz : transform f 0 = ∫ y in K, w y 0 := by
    rw [transform, norm_zero, inv_zero, zero_mul]
    refine tendsto_nhds_unique ((tendsto_transform hd).congr' ?_)
      ((hi _ h0).cd2.continuousAt.mono_left nhdsWithin_le_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0), self_mem_nhdsWithin]
    exact he
  intro x hx
  apply (hi _ hx).congr
  filter_upwards [hU.mem_nhds hx] with z hz'
  rcases eq_or_ne z 0 with rfl | h
  · exact hz
  · exact he _ hz' h

theorem harm_transform (hf : IsHarmonicOn f {x | 1 < ‖x‖})
    (hd : f =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ 2)) :
    IsHarmonicOn (transform f) (ball 0 1) := by
  intro x hx
  obtain ⟨r, hr, hr1⟩ := exists_between (mem_ball_zero_iff.mp hx)
  have hr₀ := (norm_nonneg x).trans_lt hr
  apply harm_transform_local hf hd ((one_lt_inv₀ hr₀).mpr hr1)
  rwa [mem_ball_zero_iff, inv_inv]

end Kelvin

/-! ### Quantitative version -/

variable [HarmTheory]

theorem boundary {f : R3 → ℝ} {r : ℝ} (hr : 0 < r) (hf : IsHarmonicOn f (closedBall 0 r)) :
    ∃ y, ‖y‖ = r ∧ ∀ x ∈ closedBall 0 r, ‖f x‖ ≤ ‖f y‖ := by
  obtain ⟨y, hy, hm⟩ := (isCompact_sphere _ _).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    (hf.analytic.continuousOn.norm.mono sphere_subset_closedBall)
  refine ⟨y, mem_sphere_zero_iff_norm.mp hy, fun x hx => ?_⟩
  have hu (a : ℝ) (ha : |a| = 1) : a * f x ≤ ‖f y‖ := by
    have hg : IsHarmonicOn (fun z => a * f z) (closedBall 0 r) := fun z hz => (hf z hz).smul _
    apply IsHarmonicOn.maximum (fun _ hz => hg _ (interior_subset hz))
      (isCompact_closedBall _ _) hg.analytic.continuousOn _ x hx
    rw [frontier_closedBall _ hr.ne']
    intro z hz
    apply (le_abs_self _).trans
    rw [abs_mul, ha, one_mul]
    exact hm hz
  rw [Real.norm_eq_abs, abs_le']
  simpa using And.intro (hu 1 (by simp)) (hu (-1) (by simp))

theorem scalar_taylor_bound (d : ℕ) {r} (hr : 0 < r) {f : R3 → ℝ} {A}
    (h0 : f 0 = 0) (hf : IsHarmonicOn f (ball 0 r)) (hb : ∀ x ∈ ball 0 r, ‖f x‖ ≤ A)
    {x} (hx : ‖x‖ ≤ 4 * r / 5) :
    ‖f x - (VJet.ofScalar d f 0).potential x‖ ≤
      2 * (5 * harmC) ^ (d + 2) * A * (‖x‖ / r) ^ (d + 2) := by
  rw [← zero_add ((VJet.ofScalar d f 0).potential x)]
  nth_rw 1 [← h0]
  change ‖f x - (HPoly.taylor d f 0).eval x‖ ≤ _
  rw [HarmProof.scalar_approx d (hf _ (mem_ball_self hr))]
  simpa only [zero_add] using HarmProof.approx_tail (d + 1) hr hx hf hb
    (le_refl ‖x‖)

open Kelvin

omit [HarmTheory] in
theorem transform_solid {d} (m : Solid (d + 1)) : transform m.eval = m.outer := by
  funext x
  rw [transform, invert, m.eval_smul, m.outer_eq, pow_succ' _ (2 * _), pow_mul, mul_assoc]

public theorem Solid.tendsto_outer {d} (m : Solid (d + 1)) :
    Tendsto m.outer (cobounded R3) (𝓝 0) := by
  have h := (tendsto_norm_cobounded_atTop (E := R3)).inv_tendsto_atTop
  have g : Tendsto invert (cobounded R3) (𝓝 0) := by
    simpa [tendsto_zero_iff_norm_tendsto_zero, invert_norm] using h
  rw [← transform_solid]
  simpa using! h.mul ((m.harm_eval 0).cd2.continuousAt.tendsto.comp g)

omit [HarmTheory] in
theorem transform_potential {d} (j : VJet d) :
    transform j.potential = j.outerPotential := by
  funext x
  rw [transform, VJet.potential_eq_sum, VJet.outerPotential_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrFun (transform_solid (j i)) x

/-- Quantitative approximation by exterior multipoles. -/
public theorem Kelvin.scalar_tail [KernelTheory] (d : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {f : R3 → ℝ}, IsHarmonicOn f {x | 1 < ‖x‖} →
      (f =O[cobounded R3] (fun x => ‖x‖⁻¹ ^ 2)) →
      ∃ (j : VJet d) (z : R3), ‖z‖ = 6 / 5 ∧ ∀ {x : R3}, 3 / 2 ≤ ‖x‖ →
        ‖f x - j.outerPotential x‖ ≤ C * ‖f z‖ * ‖x‖⁻¹ ^ (d + 3) := by
  have hc := harmC_pos
  refine ⟨2 * (5 * harmC) ^ (d + 2) * (6 / 5) * (6 / 5) ^ (d + 2), by positivity, ?_⟩
  intro f hf hd
  have hr : (0 : ℝ) < 5 / 6 := by norm_num
  have hT : IsHarmonicOn (transform f) (closedBall 0 (5 / 6)) := fun _ hx =>
    harm_transform hf hd _ (closedBall_subset_ball (by norm_num) hx)
  obtain ⟨y, hy', hb⟩ := boundary hr hT
  let p := VJet.ofScalar d (transform f) 0
  refine ⟨p, invert y, by rw [invert_norm, hy', inv_div], ?_⟩
  intro x hx
  have hx₀ := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx)
  have hy : ‖invert x‖ ≤ 2 / 3 := by
    rw [invert_norm]
    simpa using inv_anti₀ (by norm_num) hx
  rw [← transform_potential, ← transform_invol f hx₀]
  change ‖‖x‖⁻¹ * transform f (invert x) - ‖x‖⁻¹ * p.potential (invert x)‖ ≤ _
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
  have h := scalar_taylor_bound d hr (f := transform f) (by simp [transform])
    (fun _ hx => hT _ (ball_subset_closedBall hx))
    (fun _ hx => hb _ (ball_subset_closedBall hx)) (x := invert x) (by linarith)
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  rw [invert_norm, transform, norm_mul, Real.norm_of_nonneg (by positivity), hy']
  ring

end SolidHarmonic

end

end OAI.Analysis.Harmonic
