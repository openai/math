module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRoundHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Abel

/-!
# Divergence theorem for an annulus or ball

Ordinary coordinate divergence on Euclidean balls in `V (n+1)`, with
the boundary integral given by actual area.

Method: polar coordinates. At each radius, a coordinate derivative
differs from a radial flux derivative (with the Jacobian included)
by rotational derivative terms, which integrate to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

variable {n : ℕ} {a b : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma integral_polar_area {f : V (n+1) → E} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), r ^ n • ∫ q, f (r • incl q) ∂area n := by
  rw [Round.integral_polar hf, Nat.add_sub_cancel]
  exact integral_congr_ae (.of_forall fun r =>
    congrArg _ (mp_incl.integral_comp me_incl (fun x => f (r • x))).symm)

public lemma annulus_integral {f : V (n+1) → E} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : IntegrableOn f (rad ⁻¹' Icc a b)) :
    (∫ x in rad ⁻¹' Icc a b, f x) = ∫ r in a..b, r ^ n • ∫ q, f (r • incl q) ∂area n := by
  have hm := (Round.meas_rad (n := n+1)) (measurableSet_Icc (a := a) (b := b))
  rw [← integral_indicator hm, integral_polar_area ((integrable_indicator_iff hm).mpr hf),
    intervalIntegral.integral_of_le hab]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_Icc_eq_integral_Ioc]
  conv_rhs =>
    rw [← inter_eq_self_of_subset_right (show Icc a b ⊆ Ici 0 from fun _ hx => ha.trans hx.1),
      ← setIntegral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
  change 0 ≤ r at hr
  by_cases h : r ∈ Icc a b <;>
    simp [indicator, rad_smul, rad_incl, abs_of_nonneg hr, h]

public lemma isCompact_annulus :
    IsCompact (rad ⁻¹' Icc a b : Set (V (n+1))) :=
  (isCompact_rad_le b).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
    (fun _ hx => hx.2)

namespace Flux

private def rot (i j : Fin (n+1)) : V (n+1) →ₗ[ℝ] V (n+1) :=
  (LinearMap.proj j).smulRight (Pi.single i 1) - (LinearMap.proj i).smulRight (Pi.single j 1)

private lemma orth (i j : Fin (n+1)) (x : V (n+1)) : x ⬝ᵥ rot i j x = 0 := by
  simp [rot, dotProduct_sub, dotProduct_smul, mul_comm]

private lemma trace (j : Fin (n+1)) (x : V (n+1)) :
    ∑ i, rot i j x i = n * x j := by
  simp [rot, Finset.sum_sub_distrib, Pi.single_apply]
  ring

private lemma radial (j : Fin (n+1)) (x : V (n+1)) (hx : x ⬝ᵥ x = 1) :
    ∑ i, x i • rot i j x = x j • x - Pi.single j 1 := by
  simp only [rot, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [show ∑ i, x i * x i = 1 from hx, one_smul]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

variable {f : V (n+1) → E}

-- Angular defect: sum of the (i, j) rotation derivatives of x_i f(x).

private def ang (j : Fin (n+1)) (f : V (n+1) → E) (x : V (n+1)) : E :=
  (n * x j) • f x + fderiv ℝ f x (x j • x - Pi.single j 1)

private lemma ang_zero (hf : ∀ x, rad x = 1 → ContDiffAt ℝ 1 f x) (j : Fin (n+1)) :
    Integrable (fun q => ang j f (incl q)) (area n) ∧
      (∫ q, ang j f (incl q) ∂area n) = 0 := by
  let g (i : Fin (n+1)) (x : V (n+1)) := x i • f x
  have hg i x (hx : rad x = 1) : ContDiffAt ℝ 1 (g i) x :=
    (contDiffAt_apply ℝ ℝ i x).smul (hf x hx)
  let d i x := fderiv ℝ (g i) x (rot i j x)
  have hd i : Integrable (d i) (roundArea (n+1)) := Round.integrable fun x hx =>
    (((hg i x hx).continuousAt_fderiv one_ne_zero).clm_apply
      (rot i j).continuous_of_finiteDimensional.continuousAt).continuousWithinAt
  have hd' i : Integrable (fun q => d i (incl q)) (area n) :=
    mp_incl.integrable_comp_of_integrable (hd i)
  have hq (q : sph n) : ang j f (incl q) = ∑ i, d i (incl q) := by
    let x := incl q
    change ang j f x = ∑ i, d i x
    have he i : d i x = fderiv ℝ f x (x i • rot i j x) + (rot i j x i) • f x := by
      have h := ((ContinuousLinearMap.proj i).hasFDerivAt.smul
        ((hf x (rad_incl q)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      unfold d
      rw [map_smul]
      exact DFunLike.congr_fun h _
    simp only [ang, he, Finset.sum_add_distrib, ← map_sum, radial j x q.2, ← Finset.sum_smul,
      trace]
    exact add_comm _ _
  simp_rw [hq]
  refine ⟨integrable_finsetSum _ (fun i _ => hd' i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hd' i)]
  exact Finset.sum_eq_zero fun i _ => (mp_incl.integral_comp me_incl (d i)).trans
    (Round.integral_skew _ (orth i j) (hg i))

-- Derivative of r ^ n x_j f(r x).

private def rate (j : Fin (n+1)) (f : V (n+1) → E) (r : ℝ) (x : V (n+1)) : E :=
  r ^ n • x j • fderiv ℝ f (r • x) x + (n * r ^ (n-1)) • x j • f (r • x)

private lemma deriv_rate {r : ℝ} (j : Fin (n+1)) (x : V (n+1))
    (hf : ContDiffAt ℝ 1 f (r • x)) :
    HasDerivAt (fun t => t ^ n • x j • f (t • x)) (rate j f r x) r := by
  have h : HasDerivAt (fun t : ℝ => t • x) x r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const x
  exact (hasDerivAt_pow n r).smul
    (((hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r h).const_smul (x j))

-- Key pointwise separation into radial and angular parts.

private lemma rate_ang {r : ℝ} (j : Fin (n+1)) (x : V (n+1))
    (hf : ContDiffAt ℝ 1 f (r • x)) (hr : r ≠ 0) :
    r ^ n • fderiv ℝ f (r • x) (Pi.single j 1) =
      rate j f r x - (r ^ n / r) • ang j (fun y => f (r • y)) x := by
  have h : (n : ℝ) * r ^ (n-1) = (r ^ n / r) * n := by
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, mul_div_cancel_right₀ _ hr, Nat.add_sub_cancel, mul_comm]
  have d y : fderiv ℝ (fun z => f (r • z)) x y = r • fderiv ℝ f (r • x) y := by
    rw [← map_smul]
    exact DFunLike.congr_fun (((hf.differentiableAt one_ne_zero).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul r)).fderiv) y
  rw [rate, h, ang, d, smul_add, smul_smul (r ^ n / r) r, div_mul_cancel₀ _ hr, map_sub,
    map_smul, smul_sub, ← mul_smul, ← mul_smul, ← mul_smul, mul_assoc]
  abel

private lemma average_rate {r : ℝ} (hf : ∀ x, rad x = 1 → ContDiffAt ℝ 1 f (r • x))
    (hr : r ≠ 0) (j : Fin (n+1)) (hi : Integrable (fun q => rate j f r (incl q)) (area n)) :
    (r ^ n • ∫ q, fderiv ℝ f (r • incl q) (Pi.single j 1) ∂area n) =
      ∫ q, rate j f r (incl q) ∂area n := by
  obtain ⟨h₁, h₂⟩ := ang_zero (f := fun x => f (r • x))
    (fun x hx => (hf x hx).comp x (contDiffAt_id.const_smul r)) j
  rw [← integral_smul]
  simp_rw [fun q => rate_ang j _ (hf _ (rad_incl q)) hr]
  rw [integral_sub hi (h₁.fun_smul (r ^ n / r)), integral_smul, h₂, smul_zero, sub_zero]

end Flux

open Flux

private lemma smul_mem (ha : 0 ≤ a) {r} (hr : r ∈ Icc a b)
    (x : V (n+1)) (hx : rad x = 1) : rad (r • x) ∈ Icc a b := by
  rwa [rad_smul, hx, mul_one, abs_of_nonneg (ha.trans hr.1)]

private lemma integrable_flux {f : V (n+1) → E} (ha : 0 ≤ a)
    (hf : ∀ x, rad x ∈ Icc a b → ContDiffAt ℝ 1 f x)
    {r} (hr : r ∈ Icc a b) (j : Fin (n+1)) :
    Integrable (fun q => incl q j • f (r • incl q)) (area n) := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr ?_)
    (HasCompactSupport.of_compactSpace _)
  intro q
  have h : ContinuousAt incl q := continuous_subtype_val.continuousAt
  exact ((continuous_apply _).continuousAt.comp h).smul
    ((hf _ (smul_mem ha hr _ (rad_incl q))).continuousAt.comp_of_eq (h.const_smul r) rfl)

private lemma integrable_partial {f : V (n+1) → E}
    (hf : ∀ x, rad x ∈ Icc a b → ContDiffAt ℝ 1 f x) (j : Fin (n+1)) :
    IntegrableOn (fun x => fderiv ℝ f x (Pi.single j 1)) (rad ⁻¹' Icc a b) :=
  ContinuousOn.integrableOn_compact isCompact_annulus
    (fun x hx => (((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt)

variable [CompleteSpace E]

/-- Integration of a partial derivative on a closed annulus. -/
public lemma annulus_partial {f : V (n+1) → E} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ x, rad x ∈ Icc a b → ContDiffAt ℝ 1 f x) (j : Fin (n+1)) :
    (∫ x in rad ⁻¹' Icc a b, fderiv ℝ f x (Pi.single j 1)) =
      b ^ n • (∫ q, incl q j • f (b • incl q) ∂area n) -
      a ^ n • (∫ q, incl q j • f (a • incl q) ∂area n) := by
  rw [annulus_integral ha hab (integrable_partial hf j), intervalIntegral.integral_of_le hab]
  have h {r} (hr : r ∈ Icc a b) x (hx : rad x = 1) :=
    hf _ (smul_mem ha hr x hx)
  let G r q := rate j f r (incl q)
  have hc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) := by
    intro p hp
    have hx : ContinuousAt (fun p => incl p.2) p :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    have hj := (continuous_apply j).continuousAt.comp hx
    have hm := continuousAt_fst.smul hx
    have hf := h hp.1 _ (rad_incl p.2)
    exact (((continuousAt_fst.pow n).smul (hj.smul
      (((hf.continuousAt_fderiv one_ne_zero).comp_of_eq hm rfl).clm_apply hx))).add
      ((continuousAt_const.mul (continuousAt_fst.pow _)).smul
        (hj.smul (hf.continuousAt.comp_of_eq hm rfl)))).continuousWithinAt
  have hi : Integrable (Function.uncurry G) ((volume.restrict (Ioc a b)).prod (area n)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      fun _ hp => ⟨Ioc_subset_Icc_self hp.1, hp.2⟩
  trans ∫ r in Ioc a b, ∫ q, G r q ∂area n
  · refine setIntegral_congr_fun measurableSet_Ioc fun r hr =>
      average_rate (h (Ioc_subset_Icc_self hr)) (ha.trans_lt hr.1).ne' j ?_
    have hr : Continuous (G r) :=
      hc.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨Ioc_subset_Icc_self hr, trivial⟩
    exact hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Change integration order so the radial derivative integrates first.
  rw [integral_integral_swap hi, ← integral_smul, ← integral_smul, ← integral_sub
    ((integrable_flux ha hf ⟨hab, le_rfl⟩ j).fun_smul (b ^ n))
    ((integrable_flux ha hf ⟨le_rfl, hab⟩ j).fun_smul (a ^ n))]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => r ^ n • incl q j • f (r • incl q)) ?_ ?_
  · rw [uIcc_of_le hab]
    exact fun r hr => deriv_rate j _ (h hr _ (rad_incl q))
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr => ⟨hr, trivial⟩

/-- Divergence theorem on a closed annulus. -/
public lemma annulus_div {f : V (n+1) → Fin (n+1) → E} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ x, rad x ∈ Icc a b → ContDiffAt ℝ 1 f x) :
    (∫ x in rad ⁻¹' Icc a b, ∑ i, fderiv ℝ f x (Pi.single i 1) i) =
      b ^ n • (∫ q, ∑ i, incl q i • f (b • incl q) i ∂area n) -
      a ^ n • (∫ q, ∑ i, incl q i • f (a • incl q) i ∂area n) := by
  have h i x (hx : rad x ∈ Icc a b) := contDiffAt_pi.mp (hf x hx) i
  trans ∫ x in rad ⁻¹' Icc a b, ∑ i, fderiv ℝ (fun y => f y i) x (Pi.single i 1)
  · refine setIntegral_congr_fun isCompact_annulus.measurableSet
      fun x hx => Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_apply ((hf x hx).differentiableAt one_ne_zero)]
    rfl
  rw [integral_finsetSum _ (fun i _ => integrable_partial (h i) i),
    integral_finsetSum _ (fun i _ => integrable_flux ha (h i) ⟨hab, le_rfl⟩ i),
    integral_finsetSum _ (fun i _ => integrable_flux ha (h i) ⟨le_rfl, hab⟩ i),
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => annulus_partial ha hab (h i) i

omit [CompleteSpace E] in
private lemma zero_flux (c : Fin (n+1) → E) :
    (∫ q, ∑ i, incl q i • c i ∂area n) = 0 := by
  let g (x : V (n+1)) := ∑ i, x i • c i
  rw [mp_incl.integral_comp me_incl g]
  have hm : MeasurePreserving Neg.neg (roundArea (n+1)) (roundArea (n+1)) :=
    Round.orthogonal (-LinearMap.id) rad_neg
  have h := hm.integral_comp measurableEmbedding_neg g
  have he x : g (-x) = - g x := by simp [g]
  simp_rw [he, integral_neg] at h
  have t : (2 : ℝ) • (∫ x, g x ∂roundArea (n+1)) = 0 :=
    (two_smul ℝ _).trans (neg_eq_iff_add_eq_zero.mp h)
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

/-- Divergence theorem on a ball. -/
public lemma ball_div {f : V (n+1) → Fin (n+1) → E} (hb : 0 ≤ b)
    (hf : ∀ x, rad x ≤ b → ContDiffAt ℝ 1 f x) :
    (∫ x in rad ⁻¹' Iic b, ∑ i, fderiv ℝ f x (Pi.single i 1) i) =
      b ^ n • (∫ q, ∑ i, incl q i • f (b • incl q) i ∂area n) := by
  have he : (rad ⁻¹' Iic b : Set (V (n+1))) = rad ⁻¹' Icc 0 b :=
    Set.ext fun x => ⟨fun h => ⟨rad_nonneg _, h⟩, fun h => h.2⟩
  rw [he, annulus_div le_rfl hb (fun x h => hf x h.2)]
  simp only [zero_smul]
  rw [zero_flux (f 0), smul_zero, sub_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph
