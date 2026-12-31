module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathAtomic
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Algebra and embedding for packet path norms

For ADS Xflat §§1–2 and Xray.
The atomic definition makes algebra estimates cheap and avoids needing
a Hilbert-transform or Besov-space development.

* `T_map` and `T_bilinear`: transfer pointwise linear and bilinear estimates.
  Core fact: `eval_le_T`.
* `T_pair_deriv`: pairing with a derivative.
* `T_bessel`, `T_components`, `T_labels_bessel`: square-sum estimates.
* `lp_diff_le_T`, `T_of_diff`: half-Besov norm comparison; recover T by
  telescoping box averages. In particular `T_of_components`.
* `lp_diff_of_test`: difference control via tests against the derivative.

Auxiliary lemmas in the namespace `Tcook`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Real Topology ComplexConjugate

/-! ## L² convenience -/

namespace Tcook

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {p : ENNReal} {f : α → E} {g : α → F}

theorem lp_two (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = √(∫ t, ‖f t‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf, Real.sqrt_eq_rpow]
  simp

theorem lp_two_sq (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  rw [lp_two hf, Real.sq_sqrt (by positivity)]

theorem lp_cs (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ t, ‖f t‖ * ‖g t‖ ∂μ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  simp only [lp_two hf.aestronglyMeasurable, lp_two hg.aestronglyMeasurable, Real.sqrt_eq_rpow]
  simpa using integral_mul_le_Lp_mul_Lq_of_nonneg (f := fun t => ‖f t‖) (g := fun t => ‖g t‖)
    (μ := μ) Real.HolderConjugate.two_two (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using hf.norm) (by simpa using hg.norm)

theorem lp_int_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {b : α → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ t, ‖b t‖ ≤ ‖f t‖ * ‖g t‖) :
    ‖∫ t, b t ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ :=
  (norm_integral_le_of_norm_le (hf.norm.integrable_mul hg.norm) (Eventually.of_forall h)).trans
    (lp_cs hf hg)

theorem lp_mono (hg : MemLp g p μ) (h : ∀ t, ‖f t‖ ≤ ‖g t‖) :
    lpNorm f p μ ≤ lpNorm g p μ :=
  (lpNorm_mono_real hg.norm h).trans (lpNorm_norm hg.aestronglyMeasurable _).le

theorem lp_mono_mul {C : ℝ} (hc : 0 ≤ C)
    (hg : MemLp g p μ) (h : ∀ t, ‖f t‖ ≤ C * ‖g t‖) :
    lpNorm f p μ ≤ C * lpNorm g p μ := by
  apply (lpNorm_mono_real (hg.norm.const_smul C) h).trans
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc, lpNorm_norm hg.aestronglyMeasurable]

theorem lp_mono_mul₂ {G : Type*} [NormedAddCommGroup G] {k : α → G}
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hg : MemLp g 2 μ) (hk : MemLp k 2 μ)
    (h : ∀ t, ‖f t‖ ≤ A * ‖g t‖ + B * ‖k t‖) :
    lpNorm f 2 μ ≤ A * lpNorm g 2 μ + B * lpNorm k 2 μ := by
  apply (lpNorm_mono_real ((hg.norm.const_smul A).add (hk.norm.const_smul B)) h).trans
  apply (lpNorm_add_le (hg.norm.const_smul A) one_le_two).trans
  rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha,
    coe_nnnorm, Real.norm_of_nonneg hb, lpNorm_norm hg.aestronglyMeasurable, lpNorm_norm hk.aestronglyMeasurable]

end Tcook

open Tcook

/-! ## Linear images -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a : ℝ → E} {b : ℝ → F} (R : ℝ)

theorem Tpath.map (ha : Tpath a) (L : E →L[ℝ] F) : Tpath (fun t => L (a t)) :=
  ⟨L.contDiff.comp ha.diff, ha.supp.comp_left L.map_zero⟩

theorem Tpath.deriv_map (ha : Tpath a) (L : E →L[ℝ] F) :
    deriv (fun t => L (a t)) = fun t => L (deriv a t) :=
  funext fun t => (L.hasFDerivAt.comp_hasDerivAt t (ha.differentiable t).hasDerivAt).deriv

theorem T_map (ha : Tpath a) (L : E →L[ℝ] F)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x, ‖L x‖ ≤ C * ‖x‖) :
    T R (fun t => L (a t)) ≤ C * T R a := by
  rw [← Real.sqrt_mul_self hc]
  refine T_interpolate R R (fun f t => L (f t))
    (fun _ _ _ _ => funext fun _ => L.map_add ..)
    (fun _ hf => hf.map L) hc hc (fun _ hf => lp_mono_mul hc hf.memLp fun _ => h _) ?_ ha
  intro f hf
  rw [Tgraph, Tgraph, hf.deriv_map, mul_add, mul_left_comm C]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (lp_mono_mul hc hf.memLp fun _ => h _) (pathMass_nonneg _))
    (lp_mono_mul hc hf.memLp_deriv fun _ => h _)

theorem T_map_one (ha : Tpath a) (L : E →L[ℝ] F)
    (h : ∀ x, ‖L x‖ ≤ ‖x‖) :
    T R (fun t => L (a t)) ≤ T R a := by
  simpa only [one_mul] using T_map R ha L zero_le_one (by simpa only [one_mul] using h)

theorem Tpath.conj {f : ℝ → ℂ} (hf : Tpath f) : Tpath (fun t => conj (f t)) :=
  hf.map Complex.conjCLE.toContinuousLinearMap

theorem T_conj {f : ℝ → ℂ} (hf : Tpath f) : T R (fun t => conj (f t)) = T R f := by
  have le {g : ℝ → ℂ} (hg : Tpath g) : T R (fun t => conj (g t)) ≤ T R g :=
    T_map_one R hg Complex.conjCLE.toContinuousLinearMap fun _ => (Complex.norm_conj _).le
  exact (le hf).antisymm (by simpa using le hf.conj)

/-! ## Embedding -/

namespace Tpath

theorem integrable (ha : Tpath a) : Integrable a :=
  ha.continuous.integrable_of_hasCompactSupport ha.supp

theorem integrable_deriv (ha : Tpath a) : Integrable (deriv a) :=
  ha.continuous_deriv.integrable_of_hasCompactSupport ha.supp.deriv

theorem tendsto (ha : Tpath a) : Tendsto a (cocompact ℝ) (𝓝 0) := by
  have h := hasCompactSupport_iff_eventuallyEq.mp ha.supp
  rw [coclosedCompact_eq_cocompact] at h
  exact tendsto_const_nhds.congr' h.symm

variable [CompleteSpace E]

theorem integral_Iic (ha : Tpath a) (t : ℝ) :
    ∫ s in Set.Iic t, deriv a s = a t :=
  ha.supp.integral_Iic_deriv_eq ha.diff t

theorem integral_Ioi (ha : Tpath a) (t : ℝ) :
    ∫ s in Set.Ioi t, deriv a s = -a t :=
  ha.supp.integral_Ioi_deriv_eq ha.diff t

theorem integral_deriv (ha : Tpath a) : ∫ t, deriv a t = 0 := by
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) ha.integrable_deriv,
    Set.compl_Iic, ha.integral_Iic, ha.integral_Ioi, add_neg_cancel]

theorem norm_le_deriv (ha : Tpath a) (t : ℝ) :
    2 * ‖a t‖ ≤ ∫ s, ‖deriv a s‖ := by
  rw [two_mul, ← integral_add_compl (measurableSet_Iic (a := t)) ha.integrable_deriv.norm,
    Set.compl_Iic]
  apply add_le_add
  · rw [← ha.integral_Iic]
    exact norm_integral_le_integral_norm _
  · rw [← norm_neg, ← ha.integral_Ioi]
    exact norm_integral_le_integral_norm _

end Tpath

private theorem scalar_eval {f : ℝ → ℝ} (hf : Tpath f) (t : ℝ) :
    ‖f t‖ ^ 2 ≤ lpNorm f 2 volume * lpNorm (deriv f) 2 volume := by
  have hsq : Tpath (f * f) := ⟨hf.diff.mul hf.diff, hf.supp.mul_left⟩
  have h := hsq.norm_le_deriv t
  have hd : (fun s => ‖deriv (f * f) s‖) = (fun s => 2 * (‖f s‖ * ‖deriv f s‖)) := by
    funext s
    rw [deriv_mul (hf.differentiable _) (hf.differentiable _), mul_comm (deriv f s),
      ← two_mul, norm_mul, norm_mul]
    norm_num
  rw [Pi.mul_apply, norm_mul, ← sq, hd, integral_const_mul] at h
  exact (le_of_mul_le_mul_left h (by norm_num)).trans (lp_cs hf.memLp hf.memLp_deriv)

theorem Tpath.eval_sq (ha : Tpath a) (t : ℝ) :
    ‖a t‖ ^ 2 ≤ lpNorm a 2 volume * lpNorm (deriv a) 2 volume := by
  obtain ⟨L, hL, ht⟩ := exists_dual_vector'' ℝ (a t)
  have hb (x) : ‖L x‖ ≤ ‖x‖ :=
    (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  change L (a t) = ‖a t‖ at ht
  have h := scalar_eval (ha.map L) t
  rw [ht, norm_norm, ha.deriv_map] at h
  exact h.trans (mul_le_mul (lp_mono ha.memLp fun _ => hb _)
    (lp_mono ha.memLp_deriv fun _ => hb _) lpNorm_nonneg lpNorm_nonneg)

theorem eval_le_Tatom (ha : Tpath a) (t : ℝ) :
    ‖a t‖ ≤ Tatom R a :=
  Real.le_sqrt_of_sq_le <| (ha.eval_sq t).trans
    (mul_le_mul_of_nonneg_left (deriv_le_Tgraph R a) lpNorm_nonneg)

/-- Pointwise embedding (constant 1). -/
theorem eval_le_T (ha : Tpath a) (t : ℝ) : ‖a t‖ ≤ T R a :=
  T_elim_one R (fun a => ‖a t‖) (fun _ _ _ _ => norm_add_le ..)
    (fun _ h => eval_le_Tatom R h t) ha

/-! ## Products -/

/--
Estimate the cost of a product. For the two inputs,
`a`, `b` are the L² norms, `x`, `y` the graph norms (or bounds).
-/
theorem geom_prod {a b x y L g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hL : 0 ≤ L)
    (hl : L ≤ √(a * x) * b) (hr : L ≤ √(b * y) * a)
    (hg : g ≤ √(b * y) * x + √(a * x) * y) :
    √(L * g) ≤ √2 * √(a * x) * √(b * y) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left hg hL).trans ?_⟩
  rw [mul_add]
  apply (add_le_add (mul_le_mul_of_nonneg_right hr (by positivity))
    (mul_le_mul_of_nonneg_right hl (by positivity))).trans
  have he : ∀ z c d : ℝ, z * c * (z * d) = z ^ 2 * (c * d) :=
    fun _ _ _ => mul_mul_mul_comm .. |>.trans (by rw [sq])
  rw [he, he, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha hx),
    Real.sq_sqrt (mul_nonneg hb hy), Real.sq_sqrt (by norm_num)]
  exact le_of_eq (by rw [mul_comm (b * y), ← two_mul, ← mul_assoc 2])

theorem Tpath.bilinear (ha : Tpath a) (hb : Tpath b) (L : E →L[ℝ] F →L[ℝ] G) :
    Tpath (fun t => L (a t) (b t)) :=
  ⟨(L.contDiff.comp ha.diff).clm_apply hb.diff,
    hb.supp.mono fun _ h hz => h (by simp only [hz, map_zero])⟩

theorem Tpath.deriv_bilinear (ha : Tpath a) (hb : Tpath b) (L : E →L[ℝ] F →L[ℝ] G)
    (t : ℝ) :
    deriv (fun s => L (a s) (b s)) t =
      L (deriv a t) (b t) + L (a t) (deriv b t) :=
  ((L.hasFDerivAt.comp_hasDerivAt t (ha.differentiable t).hasDerivAt).clm_apply
    (hb.differentiable t).hasDerivAt).deriv

theorem Tatom_bilinear (ha : Tpath a) (hb : Tpath b) (S : ℝ)
    (L : E →L[ℝ] F →L[ℝ] G) (hL : ∀ x y, ‖L x y‖ ≤ ‖x‖ * ‖y‖) :
    Tatom R (fun t => L (a t) (b t)) ≤ √2 * Tatom R a * Tatom S b := by
  let f : ℝ → G := fun t => L (a t) (b t)
  have hl (t y) : ‖L (a t) y‖ ≤ Tatom R a * ‖y‖ :=
    (hL ..).trans (mul_le_mul_of_nonneg_right (eval_le_Tatom R ha t) (norm_nonneg _))
  have hr (x t) : ‖L x (b t)‖ ≤ Tatom S b * ‖x‖ :=
    (hL ..).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (eval_le_Tatom S hb t) (norm_nonneg _))
  have h₁ : lpNorm f 2 volume ≤ Tatom R a * lpNorm b 2 volume :=
    lp_mono_mul (Tatom_nonneg ..) hb.memLp (fun _ => hl ..)
  have h₂ : lpNorm f 2 volume ≤ Tatom S b * lpNorm a 2 volume :=
    lp_mono_mul (Tatom_nonneg ..) ha.memLp (fun _ => hr ..)
  have hd : lpNorm (deriv f) 2 volume ≤
      Tatom S b * lpNorm (deriv a) 2 volume + Tatom R a * lpNorm (deriv b) 2 volume := by
    apply lp_mono_mul₂ (Tatom_nonneg ..) (Tatom_nonneg ..) ha.memLp_deriv hb.memLp_deriv
    intro t
    unfold f
    rw [ha.deriv_bilinear hb L]
    exact (norm_add_le ..).trans (add_le_add (hr ..) (hl ..))
  have hg : Tgraph R f ≤ Tatom S b * Tgraph R a + Tatom R a * Tgraph S b := by
    apply (add_le_add (mul_le_mul_of_nonneg_left h₂ (pathMass_nonneg R)) hd).trans
    rw [mul_left_comm, ← add_assoc, ← mul_add]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (deriv_le_Tgraph ..) (Tatom_nonneg ..))
  exact geom_prod lpNorm_nonneg lpNorm_nonneg (Tgraph_nonneg ..) (Tgraph_nonneg ..)
    lpNorm_nonneg h₁ h₂ hg

/-- Algebra estimate. No scale ordering needed. -/
theorem T_bilinear (ha : Tpath a) (hb : Tpath b) (S : ℝ)
    (L : E →L[ℝ] F →L[ℝ] G) (hL : ∀ x y, ‖L x y‖ ≤ ‖x‖ * ‖y‖) :
    T R (fun t => L (a t) (b t)) ≤ √2 * T R a * T S b := by
  refine T_elim₂ R S (fun a b => T R (fun t => L (a t) (b t))) ?_ ?_
    (Real.sqrt_nonneg _) (fun _ _ h k => (T_le_atom R (h.bilinear k L)).trans
      (Tatom_bilinear R h k S L hL)) ha hb
  · intro x y z hx hy hz
    simp only [Pi.add_apply, map_add, add_apply]
    exact T_add_le R (hx.bilinear hz L) (hy.bilinear hz L)
  · intro x y z hx hy hz
    simp only [Pi.add_apply, map_add]
    exact T_add_le R (hx.bilinear hy L) (hx.bilinear hz L)

section

variable {𝕜 : Type} [RCLike 𝕜] {f g : ℝ → 𝕜}

theorem Tpath.mul (hf : Tpath f) (hg : Tpath g) : Tpath (f * g) :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ 𝕜)

theorem T_mul (hf : Tpath f) (hg : Tpath g) (S : ℝ) :
    T R (f * g) ≤ √2 * T R f * T S g :=
  T_bilinear R hf hg S (ContinuousLinearMap.mul ℝ 𝕜) norm_mul_le

variable [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]

theorem Tpath.smul (hf : Tpath f) (ha : Tpath a) : Tpath (f • a) :=
  hf.bilinear ha (ContinuousLinearMap.lsmul ℝ 𝕜)

/-- Here the scale of the product matches that of the scalar;
one can also use the other scale via the general lemma. -/
theorem T_smul_fun (hf : Tpath f) (ha : Tpath a) (S : ℝ) :
    T R (f • a) ≤ √2 * T R f * T S a :=
  T_bilinear R hf ha S (ContinuousLinearMap.lsmul ℝ 𝕜) norm_smul_le

end

section

variable (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {a' : ℝ → E}

theorem Tpath.inner (ha : Tpath a) (hb : Tpath a') :
    Tpath (fun t => inner 𝕜 (a t) (a' t)) :=
  ha.bilinear hb (isBoundedBilinearMap_inner (𝕜 := 𝕜)).toContinuousLinearMap

theorem T_inner (ha : Tpath a) (hb : Tpath a') (S : ℝ) :
    T R (fun t => inner 𝕜 (a t) (a' t)) ≤ √2 * T R a * T S a' :=
  T_bilinear R ha hb S (isBoundedBilinearMap_inner (𝕜 := 𝕜)).toContinuousLinearMap
    (fun x y => norm_inner_le_norm x y)

end

/-! ## Pairing with a derivative -/

theorem Tcook.int_bilin (ha : Continuous a) (hs : HasCompactSupport a)
    (hb : Continuous b) (L : E →L[ℝ] F →L[ℝ] G) :
    Integrable (fun t => L (a t) (b t)) :=
  ((L.continuous.comp ha).clm_apply hb).integrable_of_hasCompactSupport
    (hs.mono fun _ h hz => h (by simp [hz]))

namespace Tpath

theorem integrable_bilinear (ha : Tpath a) (L : E →L[ℝ] F →L[ℝ] G)
    (hb : Continuous b) : Integrable fun t => L (a t) (b t) :=
  int_bilin ha.continuous ha.supp hb L

theorem integrable_bilinear_deriv (ha : Tpath a) (L : E →L[ℝ] F →L[ℝ] G)
    (hb : Continuous b) : Integrable fun t => L (deriv a t) (b t) :=
  int_bilin ha.continuous_deriv ha.supp.deriv hb L

theorem parts_bilinear (ha : Tpath a) (hb : ContDiff ℝ 1 b)
    (L : E →L[ℝ] F →L[ℝ] G) :
    ∫ t, L (a t) (deriv b t) = -∫ t, L (deriv a t) (b t) :=
  integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (fun t _ => (ha.differentiable t).hasDerivAt)
    (fun t _ => (hb.differentiable one_ne_zero t).hasDerivAt)
    (ha.integrable_bilinear L hb.continuous_deriv_one)
    (ha.integrable_bilinear_deriv L hb.continuous)
    (ha.integrable_bilinear L hb.continuous)

end Tpath

theorem T_pair_deriv (ha : Tpath a) (hb : Tpath b) (S : ℝ)
    (L : E →L[ℝ] F →L[ℝ] G) (hL : ∀ x y, ‖L x y‖ ≤ ‖x‖ * ‖y‖) :
    ‖∫ t, L (a t) (deriv b t)‖ ≤ T R a * T S b := by
  rw [← one_mul (T R a), ← Real.sqrt_one, ← one_mul (1 : ℝ)]
  refine T_cross R S (fun a b => ‖∫ t, L (a t) (deriv b t)‖)
    ?_ ?_ zero_le_one zero_le_one ?_ ?_ ha hb
  · intro _ _ _ hx hy hz
    simp only [Pi.add_apply, map_add, add_apply]
    rw [integral_add (hx.integrable_bilinear L hz.continuous_deriv)
      (hy.integrable_bilinear L hz.continuous_deriv)]
    exact norm_add_le ..
  · intro _ _ _ hx hy hz
    simp only [deriv_add (hy.differentiable _) (hz.differentiable _), map_add]
    rw [integral_add (hx.integrable_bilinear L hy.continuous_deriv)
      (hx.integrable_bilinear L hz.continuous_deriv)]
    exact norm_add_le ..
  · intro x y hx hy
    rw [one_mul]
    exact (lp_int_le hx.memLp hy.memLp_deriv fun _ => hL ..).trans
      (mul_le_mul_of_nonneg_left (deriv_le_Tgraph ..) lpNorm_nonneg)
  · intro x y hx hy
    rw [one_mul, hx.parts_bilinear hy.diff, norm_neg]
    exact (lp_int_le hx.memLp_deriv hy.memLp fun _ => hL ..).trans
      (mul_le_mul_of_nonneg_right (deriv_le_Tgraph ..) lpNorm_nonneg)

section

variable (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {a' : ℝ → E}

theorem Tpath.integrable_inner (ha : Tpath a) (hb : Continuous a') :
    Integrable (fun t => Inner.inner 𝕜 (a t) (a' t)) :=
  ha.integrable_bilinear
    (isBoundedBilinearMap_inner (𝕜 := 𝕜)).toContinuousLinearMap hb

theorem Tpath.integrable_inner_deriv (ha : Tpath a) (hb : Continuous a') :
    Integrable (fun t => Inner.inner 𝕜 (deriv a t) (a' t)) :=
  ha.integrable_bilinear_deriv
    (isBoundedBilinearMap_inner (𝕜 := 𝕜)).toContinuousLinearMap hb

theorem Tpath.parts (ha : Tpath a) (hb : ContDiff ℝ 1 a') :
    ∫ t, Inner.inner 𝕜 (a t) (deriv a' t) = -∫ t, Inner.inner 𝕜 (deriv a t) (a' t) :=
  ha.parts_bilinear hb
    (isBoundedBilinearMap_inner (𝕜 := 𝕜)).toContinuousLinearMap

theorem T_inner_deriv (ha : Tpath a) (hb : Tpath a') (S : ℝ) :
    ‖∫ t, Inner.inner 𝕜 (a t) (deriv a' t)‖ ≤ T R a * T S a' :=
  T_pair_deriv R ha hb S (isBoundedBilinearMap_inner (𝕜 := 𝕜)).toContinuousLinearMap
    (fun x y => norm_inner_le_norm x y)

end

/-! ## Square functions: vector to scalar -/

variable {ι : Type} [Fintype ι]

namespace Tcook

theorem rss_mono {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    √(∑ i, x i ^ 2) ≤ √(∑ i, y i ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hx i) (h i) _)

theorem rss_mul {c : ℝ} (hc : 0 ≤ c) (x : ι → ℝ) :
    √(∑ i, (c * x i) ^ 2) = c * √(∑ i, x i ^ 2) := by
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem rss_add (x y : ι → ℝ) :
    √(∑ i, (x i + y i) ^ 2) ≤ √(∑ i, x i ^ 2) + √(∑ i, y i ^ 2) := by
  let e (z : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 z
  simpa [EuclideanSpace.norm_eq, e] using norm_add_le (e x) (e y)

theorem rss_geom (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    √(∑ i, √(x i * y i) ^ 2) ≤ √(√(∑ i, x i ^ 2) * √(∑ i, y i ^ 2)) := by
  simp only [Real.sq_sqrt (mul_nonneg (hx _) (hy _))]
  exact Real.sqrt_le_sqrt (Real.sum_mul_le_sqrt_mul_sqrt ..)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V : Type*} [NormedAddCommGroup V]

theorem lp_sq_int {f : α → V} (hf : MemLp f 2 μ) :
    Integrable (fun t => ‖f t‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (by simpa using hf) (by norm_num)

theorem lp_sum_sq {g : ι → α → V} (hg : ∀ i, MemLp (g i) 2 μ) :
    ∑ i, lpNorm (g i) 2 μ ^ 2 = ∫ t, ∑ i, ‖g i t‖ ^ 2 ∂μ := by
  rw [integral_finsetSum _ (fun i _ => lp_sq_int (hg i))]
  exact Finset.sum_congr rfl fun i _ => lp_two_sq (hg i).aestronglyMeasurable

theorem lp_bessel {f : α → E} (hf : MemLp f 2 μ) (L : ι → E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ∑ i, ‖L i x‖ ^ 2 ≤ c * ‖x‖ ^ 2) :
    √(∑ i, lpNorm (fun t => L i (f t)) 2 μ ^ 2) ≤ √c * lpNorm f 2 μ := by
  have hg (i) : MemLp (fun t => L i (f t)) 2 μ := (L i).comp_memLp' hf
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg, ?_⟩
  rw [mul_pow, Real.sq_sqrt hc, lp_two_sq hf.aestronglyMeasurable, ← integral_const_mul, lp_sum_sq hg]
  exact integral_mono (integrable_finsetSum _ fun i _ => lp_sq_int (hg i))
    ((lp_sq_int hf).const_mul _) fun _ => h _

end Tcook

theorem Tgraph_bessel (ha : Tpath a) (L : ι → E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ∑ i, ‖L i x‖ ^ 2 ≤ c * ‖x‖ ^ 2) :
    √(∑ i, Tgraph R (fun t => L i (a t)) ^ 2) ≤ √c * Tgraph R a := by
  simp only [Tgraph, ha.deriv_map]
  apply (rss_add ..).trans
  rw [rss_mul (pathMass_nonneg R), mul_add, mul_left_comm (√c)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (lp_bessel ha.memLp L hc h) (pathMass_nonneg _))
    (lp_bessel ha.memLp_deriv L hc h)

theorem Tatom_bessel (ha : Tpath a) (L : ι → E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ∑ i, ‖L i x‖ ^ 2 ≤ c * ‖x‖ ^ 2) :
    √(∑ i, Tatom R (fun t => L i (a t)) ^ 2) ≤ √c * Tatom R a := by
  unfold Tatom
  apply (rss_geom _ _ (fun _ => lpNorm_nonneg) (fun _ => Tgraph_nonneg ..)).trans
  rw [← geom_scale (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul (lp_bessel ha.memLp L hc h)
    (Tgraph_bessel R ha L hc h) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg))

/-- Transfer a square-function bound to packet paths. -/
theorem T_bessel (ha : Tpath a) (L : ι → E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ∑ i, ‖L i x‖ ^ 2 ≤ c * ‖x‖ ^ 2) :
    √(∑ i, T R (fun t => L i (a t)) ^ 2) ≤ √c * T R a := by
  let f (x : ℝ → E) (i) := T R (fun t => L i (x t))
  refine T_elim R (fun x => √(∑ i, f x i ^ 2)) ?_ (Real.sqrt_nonneg _) ?_ ha
  · intro x y hx hy
    apply le_trans _ (rss_add ..)
    refine rss_mono (fun _ => T_nonneg ..) (fun i => ?_)
    simp only [f, Pi.add_apply, map_add]
    exact T_add_le R (hx.map _) (hy.map _)
  · intro x hx
    exact (rss_mono (fun _ => T_nonneg ..) (fun i => T_le_atom R (hx.map (L i)))).trans
      (Tatom_bessel R hx L hc h)

/-! ## Label components -/

section

variable {𝕜 : Type} [RCLike 𝕜] {u : ℝ → EuclideanSpace 𝕜 ι}

theorem Tpath.component (hu : Tpath u) (i : ι) : Tpath (fun t => u t i) :=
  hu.map (PiLp.proj 2 (fun _ => 𝕜) i)

theorem tpath_components : Tpath u ↔ ∀ i, Tpath (fun t => u t i) := by
  refine ⟨fun hu => hu.component, fun h => ⟨(contDiff_piLp _).mpr fun i => (h i).diff, ?_⟩⟩
  rw [hasCompactSupport_iff_eventuallyEq]
  have he : ∀ᶠ t in coclosedCompact ℝ, ∀ i, u t i = 0 :=
    eventually_all.mpr fun i => hasCompactSupport_iff_eventuallyEq.mp (h i).supp
  filter_upwards [he] with t ht
  ext i
  exact ht i

theorem Tpath.deriv_component (hu : Tpath u) (i : ι) :
    deriv (fun t => u t i) = fun t => deriv u t i :=
  hu.deriv_map (PiLp.proj 2 (fun _ => 𝕜) i)

theorem T_components (hu : Tpath u) :
    √(∑ i, T R (fun t => u t i) ^ 2) ≤ T R u := by
  let L (i : ι) : EuclideanSpace 𝕜 ι →L[ℝ] 𝕜 := PiLp.proj 2 (fun _ => 𝕜) i
  have h := T_bessel R hu L zero_le_one fun x => by
    rw [one_mul, EuclideanSpace.norm_sq_eq]
    exact le_rfl
  rw [Real.sqrt_one, one_mul] at h
  exact h

theorem Tcook.lp_components {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → EuclideanSpace 𝕜 ι} (hv : MemLp v 2 μ) :
    √(∑ i, lpNorm (fun t => v t i) 2 μ ^ 2) = lpNorm v 2 μ := by
  have h (i) : MemLp (fun t => v t i) 2 μ :=
    (PiLp.proj (𝕜 := 𝕜) 2 (fun _ => 𝕜) i).comp_memLp' hv
  rw [lp_sum_sq h, lp_two hv.aestronglyMeasurable]
  simp_rw [EuclideanSpace.norm_sq_eq]

omit [Fintype ι] in
/-- Components of a pointwise diagonal multiplier (via the ordinary action). -/
theorem label_smul_apply (c : ι → 𝕜) (x : EuclideanSpace 𝕜 ι) (i : ι) :
    (c • x) i = c i * x i := rfl

theorem Tcook.label_smul_norm {c : ι → 𝕜} {A : ℝ} (hA : 0 ≤ A) (h : ∀ i, ‖c i‖ ≤ A)
    (x : EuclideanSpace 𝕜 ι) : ‖c • x‖ ≤ A * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← rss_mul hA]
  refine rss_mono (fun _ => norm_nonneg _) fun i => ?_
  rw [label_smul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

/-- Diagonal multiplication. -/
def labelMap (c : ι → 𝕜) : EuclideanSpace 𝕜 ι →L[ℝ] EuclideanSpace 𝕜 ι :=
  ((LinearMap.lsmul _ _ c).restrictScalars ℝ).toContinuousLinearMap

theorem labelMap_apply (c : ι → 𝕜) (x : EuclideanSpace 𝕜 ι) : labelMap c x = c • x := rfl

theorem Tpath.labels (hu : Tpath u) (c : ι → 𝕜) : Tpath (fun t => c • u t) :=
  hu.map (labelMap c)

/-- E.g., restriction to a subset of labels. -/
theorem T_labels (hu : Tpath u) {c : ι → 𝕜} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ‖c i‖ ≤ A) :
    T R (fun t => c • u t) ≤ A * T R u :=
  T_map R hu (labelMap c) hA (label_smul_norm hA h)

/-- For label restrictions this gives the root sum of squares controlled by
the square root of the maximum overlap multiplicity. -/
theorem T_labels_bessel (hu : Tpath u) {κ : Type} [Fintype κ]
    {c : κ → ι → 𝕜} {A : ℝ} (hA : 0 ≤ A) (h : ∀ i, ∑ j, ‖c j i‖ ^ 2 ≤ A) :
    √(∑ j, T R (fun t => c j • u t) ^ 2) ≤ √A * T R u := by
  apply T_bessel R hu (fun j => labelMap (c j)) hA
  intro x
  change ∑ j, ‖c j • x‖ ^ 2 ≤ _
  simp_rw [EuclideanSpace.norm_sq_eq, label_smul_apply, norm_mul, mul_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

attribute [irreducible] labelMap

variable {c : ℝ → ι → 𝕜}

theorem Tpath.weights (hu : Tpath u) (hc : ∀ i, ContDiff ℝ 1 fun t => c t i) :
    Tpath (c • u) := by
  apply tpath_components.mpr
  intro i
  change Tpath ((fun t => c t i) * fun t => u t i)
  exact ⟨(hc i).mul (hu.component i).diff, (hu.component i).supp.mul_left⟩

theorem Tpath.deriv_weights (hu : Tpath u) (hc : ∀ i, ContDiff ℝ 1 fun t => c t i)
    (t : ℝ) : deriv (c • u) t =
      (fun i => deriv (fun s => c s i) t) • u t + c t • deriv u t := by
  ext i
  have h := congrFun ((hu.weights hc).deriv_component i) t
  change deriv ((fun t => c t i) * fun t => u t i) t = _ at h
  rw [deriv_mul ((hc i).differentiable one_ne_zero t) ((hu.component i).differentiable t),
    hu.deriv_component] at h
  exact h.symm

end

/-! ## Differences and moving averages -/

/-- Forward difference. -/
def tdiff {V : Type} [Sub V] (h : ℝ) (f : ℝ → V) : ℝ → V :=
  fun t => f (t + h) - f t

/-- Short integral (unnormalized box). -/
def tbox (h : ℝ) (a : ℝ → E) : ℝ → E := fun t => ∫ s in t..t+h, a s

namespace Tcook

theorem tbox_apply (h : ℝ) (a : ℝ → E) (t : ℝ) : tbox h a t = ∫ s in t..t+h, a s := rfl

theorem tbox_apply' (h : ℝ) (a : ℝ → E) (t : ℝ) :
    tbox h a t = ∫ s in (0:ℝ)..h, a (t + s) := by
  rw [intervalIntegral.integral_comp_add_left, add_zero, tbox_apply]

attribute [irreducible] tbox

theorem tbox_supp (h : ℝ) (ha : HasCompactSupport a) : HasCompactSupport (tbox h a) := by
  refine .of_support_subset_isCompact
    ((ha.isCompact.prod (isCompact_uIcc (a := 0) (b := h))).image
      (continuous_fst.sub continuous_snd)) ?_
  intro t ht
  by_contra hx
  apply ht
  rw [tbox_apply']
  have he : Set.EqOn (fun s => a (t + s)) (fun _ => 0) (Set.uIcc 0 h) :=
    fun s hs => by_contra fun hn => hx
      ⟨(t+s, s), ⟨subset_tsupport _ hn, hs⟩, add_sub_cancel_right ..⟩
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_zero]

section
variable [CompleteSpace E]

theorem primitive_hasDeriv (ha : Continuous a) (u t : ℝ) :
    HasDerivAt (fun t => ∫ s in u..t, a s) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable ..)
    (ha.stronglyMeasurableAtFilter ..) ha.continuousAt

theorem primitive_deriv (ha : Continuous a) (u : ℝ) :
    deriv (fun t => ∫ s in u..t, a s) = a :=
  funext fun t => (primitive_hasDeriv ha u t).deriv

theorem primitive_contDiff (ha : Continuous a) (u : ℝ) :
    ContDiff ℝ 1 (fun t => ∫ s in u..t, a s) :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (primitive_hasDeriv ha u t).differentiableAt,
    by rwa [primitive_deriv ha]⟩

theorem tbox_hasDeriv (h : ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (tbox h a) (tdiff h a t) t := by
  let p (t) := ∫ s in (0:ℝ)..t, a s
  have he : tbox h a = (fun t => p (t + h)) - p := funext fun u =>
    (tbox_apply ..).trans (eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (ha.intervalIntegrable ..) (ha.intervalIntegrable ..)))
  rw [he]
  have hd : HasDerivAt (fun t => p (t + h)) (a (t + h)) t := by
    simpa only [Function.comp_def, one_smul, p] using
      (primitive_hasDeriv ha 0 (t + h)).scomp t ((hasDerivAt_id' t).add_const h)
  exact hd.sub (primitive_hasDeriv ha 0 t)

theorem tbox_deriv (h : ℝ) (ha : Continuous a) :
    deriv (tbox h a) = tdiff h a :=
  funext fun t => (tbox_hasDeriv h ha t).deriv

theorem tbox_contDiff (h : ℝ) (ha : Continuous a) : ContDiff ℝ 1 (tbox h a) :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (tbox_hasDeriv h ha t).differentiableAt, by
    rw [tbox_deriv h ha]
    exact (ha.comp (continuous_id.add_const h)).sub ha⟩

theorem tbox_path (h : ℝ) (ha : Continuous a) (hs : HasCompactSupport a) :
    Tpath (tbox h a) := ⟨tbox_contDiff h ha, tbox_supp h hs⟩

theorem tbox_of_deriv (h : ℝ) (ha : ContDiff ℝ 1 a) :
    tbox h (deriv a) = tdiff h a :=
  funext fun _ => (tbox_apply ..).trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (ha.differentiable one_ne_zero s).hasDerivAt)
    (ha.continuous_deriv_one.intervalIntegrable ..))

end

/-! ### Move a difference between factors -/

theorem transfer_diff (ha : Continuous a) (hs : HasCompactSupport a)
    (hb : Continuous b) (L : E →L[ℝ] F →L[ℝ] G) (h : ℝ) :
    ∫ t, L (a t) (tdiff h b t) = ∫ t, L (tdiff (-h) a t) (b t) := by
  have ha' : Continuous (fun t => a (t + -h)) := ha.comp (continuous_id.add_const (-h))
  have hb' : Continuous (fun t => b (t + h)) := hb.comp (continuous_id.add_const h)
  have hs' : HasCompactSupport (fun t => a (t + -h)) := hs.comp_homeomorph (.addRight (-h))
  simp only [tdiff, map_sub, sub_apply,
    integral_sub (int_bilin ha hs hb' L) (int_bilin ha hs hb L),
    integral_sub (int_bilin ha' hs' hb L) (int_bilin ha hs hb L)]
  simpa using congrArg (· - ∫ t, L (a t) (b t))
    (integral_add_right_eq_self (μ := volume) (fun t => L (a (t + -h)) (b t)) h)

theorem transfer_box [CompleteSpace E] (ha : Continuous a) (hs : HasCompactSupport a)
    (hb : ContDiff ℝ 1 b) (L : E →L[ℝ] F →L[ℝ] G) (h : ℝ) :
    ∫ t, L (a t) (tdiff h b t) = -∫ t, L (tbox (-h) a t) (deriv b t) := by
  rw [transfer_diff ha hs hb.continuous, (tbox_path (-h) ha hs).parts_bilinear hb L,
    neg_neg, tbox_deriv _ ha]

theorem integral_tbox_real (h : ℝ) {a : ℝ → ℝ} (ha : Continuous a)
    (hs : HasCompactSupport a) :
    ∫ t, tbox h a t = h * ∫ t, a t := by
  have e : ∫ t, a t * tdiff (-h) id t = -∫ t, tbox (- -h) a t * deriv id t :=
    transfer_box ha hs contDiff_id (ContinuousLinearMap.mul ℝ ℝ) (-h)
  simpa [tdiff, integral_neg, integral_const_mul, mul_comm _ h] using e.symm

/-! ### L² bounds -/

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem lp_const (c : ℝ) :
    lpNorm (fun _ => c) 2 μ = √(μ.real Set.univ) * |c| := by
  rw [lp_two aestronglyMeasurable_const, integral_const, smul_eq_mul,
    Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]

theorem lp_integral {f : α → E} (hf : MemLp f 2 μ) :
    ‖∫ t, f t ∂μ‖ ≤ √(μ.real Set.univ) * lpNorm f 2 μ :=
  (lp_int_le (b := f) (memLp_const (1 : ℝ)) hf (fun _ => by simp)).trans
    (by rw [lp_const, abs_one, mul_one])

theorem lp_integral_sq {f : α → E} (hf : MemLp f 2 μ) :
    ‖∫ t, f t ∂μ‖ ^ 2 ≤ μ.real Set.univ * ∫ t, ‖f t‖ ^ 2 ∂μ :=
  (pow_le_pow_left₀ (norm_nonneg _) (lp_integral hf) 2).trans (by
    rw [mul_pow, lp_two_sq hf.aestronglyMeasurable, Real.sq_sqrt measureReal_nonneg])

end

theorem lp_interval_sq (ha : MemLp a 2 volume) (u v : ℝ) :
    ‖∫ t in u..v, a t‖ ^ 2 ≤ (v - u) * ∫ t in u..v, ‖a t‖ ^ 2 := by
  have h {x y : ℝ} (hxy : x ≤ y) : ‖∫ t in x..y, a t‖ ^ 2 ≤
      (y - x) * ∫ t in x..y, ‖a t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
    simpa [Measure.real, sub_nonneg.mpr hxy] using lp_integral_sq (ha.restrict (Set.Ioc x y))
  rcases le_total u v with huv | hvu
  · exact h huv
  · rw [intervalIntegral.integral_symm v u, intervalIntegral.integral_symm v u,
      norm_neg, mul_neg, ← neg_mul, neg_sub]
    exact h hvu

theorem lp_tbox [CompleteSpace E] (h : ℝ) (ha : Continuous a) (hs : HasCompactSupport a) :
    lpNorm (tbox h a) 2 volume ≤ |h| * lpNorm a 2 volume := by
  have hf : MemLp a 2 volume := ha.memLp_of_hasCompactSupport hs
  have hg := (tbox_path h ha hs).memLp
  have hs' : HasCompactSupport (fun t => ‖a t‖ ^ 2) :=
    hs.comp_left (g := fun x => ‖x‖ ^ 2) (by simp)
  have hc : Continuous (fun t => ‖a t‖ ^ 2) := ha.norm.pow 2
  apply le_of_sq_le_sq _ (mul_nonneg (abs_nonneg _) lpNorm_nonneg)
  rw [lp_two_sq hg.aestronglyMeasurable, mul_pow, lp_two_sq hf.aestronglyMeasurable, sq_abs, sq, mul_assoc,
    ← integral_tbox_real h hc hs', ← integral_const_mul]
  refine integral_mono (lp_sq_int hg) ((tbox_path h hc hs').integrable.const_mul h) fun t => ?_
  rw [tbox_apply, tbox_apply]
  simpa using lp_interval_sq hf t (t + h)

omit [NormedSpace ℝ E] in
theorem mem_shift (h : ℝ) (ha : MemLp a 2 volume) :
    MemLp (fun t => a (t + h)) 2 volume :=
  ha.comp_measurePreserving (measurePreserving_add_right volume h)

omit [NormedSpace ℝ E] in
theorem lp_shift (h : ℝ) (ha : MemLp a 2 volume) :
    lpNorm (fun t => a (t + h)) 2 volume = lpNorm a 2 volume := by
  rw [lp_two (mem_shift h ha).aestronglyMeasurable, lp_two ha.aestronglyMeasurable,
    integral_add_right_eq_self (fun t => ‖a t‖ ^ 2) h]

omit [NormedSpace ℝ E] in
theorem lp_diff (h : ℝ) (ha : MemLp a 2 volume) :
    lpNorm (tdiff h a) 2 volume ≤ 2 * lpNorm a 2 volume :=
  (lpNorm_sub_le (g := a) (mem_shift h ha) one_le_two).trans (by rw [lp_shift h ha, two_mul])

end Tcook

namespace Tpath

theorem shift (ha : Tpath a) (h : ℝ) : Tpath (fun t => a (t + h)) :=
  ⟨ha.diff.comp (contDiff_id.add contDiff_const), ha.supp.comp_homeomorph (.addRight h)⟩

theorem deriv_shift (ha : Tpath a) (h : ℝ) :
    deriv (fun t => a (t + h)) = fun t => deriv a (t + h) := by
  funext t
  simpa [Function.comp_def] using ((ha.differentiable (t+h)).hasDerivAt.scomp t
    ((hasDerivAt_id' t).add_const h)).deriv

theorem diff_path (ha : Tpath a) (h : ℝ) : Tpath (tdiff h a) :=
  (ha.shift h).sub ha

theorem deriv_diff (ha : Tpath a) (h : ℝ) : deriv (tdiff h a) = tdiff h (deriv a) := by
  funext t
  change deriv ((fun t => a (t + h)) - a) t = _
  rw [deriv_sub ((ha.shift h).differentiable t) (ha.differentiable t), ha.deriv_shift]
  rfl

theorem lp_diff_le_deriv [CompleteSpace E] (ha : Tpath a) (h : ℝ) :
    lpNorm (tdiff h a) 2 volume ≤ |h| * lpNorm (deriv a) 2 volume := by
  rw [← tbox_of_deriv h ha.diff]
  exact lp_tbox h ha.continuous_deriv ha.supp.deriv

end Tpath

theorem Tatom_shift (ha : Tpath a) (h : ℝ) :
    Tatom R (fun t => a (t + h)) = Tatom R a := by
  rw [Tatom, Tatom, Tgraph, Tgraph, ha.deriv_shift,
    lp_shift h ha.memLp, lp_shift h ha.memLp_deriv]

theorem T_shift (ha : Tpath a) (h : ℝ) :
    T R (fun t => a (t + h)) = T R a := by
  have le (s : ℝ) {u : ℝ → E} (hu : Tpath u) :
      T R (fun t => u (t + s)) ≤ T R u :=
    T_elim_one R (fun x => T R (fun t => x (t + s)))
      (fun _ _ hx hy => T_add_le R (hx.shift s) (hy.shift s))
      (fun _ hx => (T_le_atom R (hx.shift s)).trans (Tatom_shift R hx s).le) hu
  exact (le h ha).antisymm (by simpa using le (-h) (ha.shift h))

theorem lp_diff_le_T [CompleteSpace E] (ha : Tpath a) (h : ℝ) :
    lpNorm (tdiff h a) 2 volume ≤ √(2 * |h|) * T R a := by
  refine T_elim R (fun a => lpNorm (tdiff h a) 2 volume) ?_ (Real.sqrt_nonneg _) ?_ ha
  · intro x y hx _
    have e : tdiff h (x + y) = tdiff h x + tdiff h y :=
      funext fun _ => add_sub_add_comm ..
    rw [e]
    exact lpNorm_add_le (hx.diff_path h).memLp one_le_two
  · intro x hx
    apply (Real.sqrt_mul_self lpNorm_nonneg).ge.trans
    exact geom_mono (by norm_num) (abs_nonneg _) lpNorm_nonneg lpNorm_nonneg
      (lp_diff h hx.memLp) ((hx.lp_diff_le_deriv h).trans
        (mul_le_mul_of_nonneg_left (deriv_le_Tgraph ..) (abs_nonneg _)))

/-- Cost of a short integral; no derivative on the input. -/
theorem Tatom_box [CompleteSpace E] (ha : Continuous a) (hs : HasCompactSupport a)
    {h : ℝ} (hh : pathMass R * |h| ≤ 1) :
    Tatom R (tbox h a) ≤ √(3 * |h|) * lpNorm a 2 volume := by
  have hl := lp_tbox h ha hs
  have hg : Tgraph R (tbox h a) ≤ 3 * lpNorm a 2 volume := by
    rw [Tgraph, tbox_deriv h ha]
    have hg := mul_le_mul_of_nonneg_left hl (pathMass_nonneg R)
    rw [← mul_assoc] at hg
    rw [show (3:ℝ) = 1 + 2 by norm_num, add_mul]
    exact add_le_add (hg.trans (mul_le_mul_of_nonneg_right hh lpNorm_nonneg))
      (lp_diff h (ha.memLp_of_hasCompactSupport hs))
  apply (geom_mono (abs_nonneg _) (by norm_num) lpNorm_nonneg (Tgraph_nonneg ..) hl hg).trans
  rw [Real.sqrt_mul_self lpNorm_nonneg, mul_comm 3]

section

variable (𝕜 : Type) [RCLike 𝕜] [InnerProductSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/--
The difference estimate from negative-norm tests on the derivative.
This also works for a primitive with compactly supported derivative.
-/
theorem lp_diff_of_test {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ContDiff ℝ 1 a) (supp : HasCompactSupport (deriv a))
    (test : ∀ f, Tpath f →
      ‖∫ t, inner 𝕜 (f t) (deriv a t)‖ ≤ A * Tatom R f + B * lpNorm f 2 volume)
    {h : ℝ} (hh : pathMass R * |h| ≤ 1) :
    lpNorm (tdiff h a) 2 volume ≤ A * √(3 * |h|) + B * |h| := by
  let b := tdiff h a
  have hb : Tpath b := by
    unfold b
    rw [← tbox_of_deriv h ha]
    exact tbox_path h ha.continuous_deriv_one supp
  have he : ∫ t, inner 𝕜 (b t) (b t) = -∫ t, inner 𝕜 (tbox (-h) b t) (deriv a t) :=
    transfer_box hb.continuous hb.supp ha
      (isBoundedBilinearMap_inner (𝕜 := 𝕜)).toContinuousLinearMap h
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at he
  rw [integral_ofReal, ← lp_two_sq hb.memLp.aestronglyMeasurable] at he
  replace he := congrArg norm he
  rw [norm_neg, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)] at he
  rcases (lpNorm_nonneg (f := b) (μ := volume) (p := 2)).eq_or_lt with hz | hz
  · exact hz.ge.trans (by positivity)
  suffices lpNorm b 2 volume ^ 2 ≤ (A * √(3 * |h|) + B * |h|) * lpNorm b 2 volume by
    rw [sq] at this
    exact le_of_mul_le_mul_right this hz
  rw [he, add_mul, mul_assoc, mul_assoc B]
  apply (test _ (tbox_path _ hb.continuous hb.supp)).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA) (mul_le_mul_of_nonneg_left ?_ hB)
  · simpa using Tatom_box R hb.continuous hb.supp (h := -h) (by simpa using hh)
  · simpa using lp_tbox (-h) hb.continuous hb.supp

end

/-! ## Recovery from differences -/

namespace Tcook

/-- Forward average. -/
def avg (h : ℝ) (a : ℝ → E) : ℝ → E := h⁻¹ • tbox h a

variable [CompleteSpace E] {h : ℝ}

theorem avgPath (ha : Tpath a) : Tpath (avg h a) :=
  (tbox_path h ha.continuous ha.supp).const_smul _

private theorem pointError (ha : Tpath a) (hh : 0 < h) (t : ℝ) :
    ‖(a - avg h a) t‖ ≤ tbox h (fun s => ‖deriv a s‖) t := by
  rw [Pi.sub_apply, avg, Pi.smul_apply, tbox_apply, tbox_apply]
  apply le_of_mul_le_mul_right _ hh
  have ht : t ≤ t + h := le_add_of_nonneg_right hh.le
  have hx (s : ℝ) (hs : s ∈ Set.uIoc t (t+h)) :
      ‖a t - a s‖ ≤ ∫ r in t..t+h, ‖deriv a r‖ := by
    rw [Set.uIoc_of_le ht] at hs
    rw [norm_sub_rev, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => (ha.differentiable s).hasDerivAt)
      (ha.continuous_deriv.intervalIntegrable ..)]
    exact (intervalIntegral.norm_integral_le_integral_norm hs.1.le).trans
      (intervalIntegral.integral_mono_interval le_rfl hs.1.le hs.2
        (Eventually.of_forall fun _ => norm_nonneg _)
        (ha.continuous_deriv.norm.intervalIntegrable ..))
  have hy := intervalIntegral.norm_integral_le_of_norm_le_const hx
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (ha.continuous.intervalIntegrable ..), intervalIntegral.integral_const,
    add_sub_cancel_left, abs_of_pos hh] at hy
  have e (x : E) : ‖x‖ * h = ‖h • x‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le, mul_comm]
  rwa [e, smul_sub, smul_inv_smul₀ hh.ne']

private theorem lpError (ha : Tpath a) (hh : 0 < h) :
    lpNorm (a - avg h a) 2 volume ≤ h * lpNorm (deriv a) 2 volume := by
  have hd : HasCompactSupport (fun s => ‖deriv a s‖) := ha.supp.deriv.comp_left (norm_zero)
  apply (lpNorm_mono_real (tbox_path h ha.continuous_deriv.norm hd).memLp (pointError ha hh)).trans
  apply (lp_tbox h ha.continuous_deriv.norm hd).trans
  rw [abs_of_pos hh, lpNorm_norm ha.memLp_deriv.aestronglyMeasurable]

private theorem derivAvg (ha : Tpath a) (hh : 0 < h) :
    lpNorm (deriv (avg h a)) 2 volume ≤ lpNorm (deriv a) 2 volume := by
  have e : deriv (avg h a) = h⁻¹ • deriv (tbox h a) :=
    funext fun t => ((tbox_path h ha.continuous ha.supp).differentiable t).hasDerivAt.const_smul
      _ |>.deriv
  rw [e, lpNorm_const_smul, coe_nnnorm, norm_inv, Real.norm_of_nonneg hh.le,
    tbox_deriv _ ha.continuous, inv_mul_le_iff₀ hh]
  simpa only [abs_of_pos hh] using ha.lp_diff_le_deriv h

private theorem T_error (ha : Tpath a) (hh : 0 < h) (hR : pathMass R * h ≤ 1) :
    T R (a - avg h a) ≤ √3 * √h * lpNorm (deriv a) 2 volume := by
  have hb : Tpath (avg h a) := avgPath ha
  have hl := lpError ha hh
  have e : deriv (a - avg h a) = deriv a - deriv (avg h a) :=
    funext fun t => deriv_sub (ha.differentiable t) (hb.differentiable t)
  have hg : Tgraph R (a - avg h a) ≤ 3 * lpNorm (deriv a) 2 volume := by
    rw [Tgraph, e, show (3:ℝ) = 1 + 2 by norm_num, add_mul, two_mul]
    refine add_le_add ?_ ((lpNorm_sub_le ha.memLp_deriv one_le_two).trans
      (add_le_add le_rfl (derivAvg ha hh)))
    apply (mul_le_mul_of_nonneg_left hl (pathMass_nonneg R)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR lpNorm_nonneg
  apply (T_le_atom R (ha.sub hb)).trans
  apply (geom_mono hh.le (by norm_num) lpNorm_nonneg (Tgraph_nonneg ..) hl hg).trans
  rw [Real.sqrt_mul_self lpNorm_nonneg, Real.sqrt_mul hh.le, mul_comm (√h)]

private theorem T_avg (ha : Tpath a) (hh : 0 < h) (hR : pathMass R * h ≤ 1) :
    T R (avg h a) ≤ √3 * (lpNorm a 2 volume / √h) := by
  rw [avg, T_smul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_le_iff₀ hh]
  apply (T_le_atom R (tbox_path h ha.continuous ha.supp)).trans
  apply (Tatom_box R ha.continuous ha.supp (by simpa only [abs_of_pos hh])).trans
  rw [abs_of_pos hh, Real.sqrt_mul (by norm_num), mul_left_comm h, ← mul_div_assoc,
    mul_assoc, mul_div_right_comm h, Real.div_sqrt]

omit [CompleteSpace E] in
private theorem avgStep (ha : Tpath a) (h : ℝ) :
    avg h a = avg (h + h) a - (2:ℝ)⁻¹ • avg h (tdiff h a) := by
  funext t
  have e : tbox (h + h) a t = tbox h a t + tbox h a (t+h) := by
    rw [tbox_apply, tbox_apply, tbox_apply, ← add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (ha.continuous.intervalIntegrable ..)
      (ha.continuous.intervalIntegrable ..)]
  have d : tbox h (tdiff h a) t = tbox h a (t+h) - tbox h a t := by
    rw [tbox_apply, tbox_apply, tbox_apply]
    unfold tdiff
    rw [intervalIntegral.integral_sub
      ((ha.shift h).continuous.intervalIntegrable ..) (ha.continuous.intervalIntegrable ..),
      intervalIntegral.integral_comp_add_right]
  simp only [avg, Pi.smul_apply, Pi.sub_apply, e, d]
  rw [← two_mul, mul_inv, smul_smul, ← smul_sub, add_comm (tbox h a t),
    add_sub_sub_cancel,
    ← two_smul ℝ, smul_smul, mul_right_comm, inv_mul_cancel₀ (by norm_num), one_mul]

private theorem T_telescope (ha : Tpath a) (hh : 0 < h) (hR : pathMass R * h ≤ 1)
    {A : ℝ} (diff : ∀ s, 0 < s → s ≤ h → lpNorm (tdiff s a) 2 volume ≤ A * √s)
    (n : ℕ) :
    T R (avg (h / 2 ^ n) a - avg h a) ≤ √3 * (n * A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s := h / 2 ^ (n + 1)
    have hs : 0 < s := div_pos hh (by positivity)
    have hs' : s ≤ h := div_le_self hh.le (one_le_pow₀ one_le_two)
    have hm : pathMass R * s ≤ 1 :=
      (mul_le_mul_of_nonneg_left hs' (pathMass_nonneg _)).trans hR
    have he : s + s = h / 2 ^ n := by
      unfold s
      rw [pow_succ, ← div_div, add_halves]
    have hd : T R (avg s (tdiff s a)) ≤ √3 * A :=
      (T_avg R (ha.diff_path s) hs hm).trans (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (Real.sqrt_pos.mpr hs)).mpr (diff s hs hs')) (Real.sqrt_nonneg _))
    rw [avgStep ha s, he, sub_right_comm]
    apply (T_sub_le R ((avgPath ha).sub (avgPath ha)) ((avgPath (ha.diff_path s)).const_smul _)).trans
    rw [T_smul, Nat.cast_succ, add_mul, one_mul, mul_add]
    exact add_le_add ih ((mul_le_of_le_one_left (T_nonneg ..) (by norm_num)).trans hd)

end Tcook

theorem T_sub_avg_of_diff [CompleteSpace E] (ha : Tpath a) {h A : ℝ}
    (hh : 0 < h) (hR : pathMass R * h ≤ 1)
    (diff : ∀ s, 0 < s → s ≤ h → lpNorm (tdiff s a) 2 volume ≤ A * √s)
    (n : ℕ) :
    T R (a - avg h a) ≤ √3 * (n * A +
      √(h / 2 ^ n) * lpNorm (deriv a) 2 volume) := by
  let s := h / 2 ^ n
  have hs : 0 < s := div_pos hh (by positivity)
  have hs' : s ≤ h := div_le_self hh.le (one_le_pow₀ one_le_two)
  have hm : pathMass R * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs' (pathMass_nonneg _)).trans hR
  have hb : Tpath (avg s a) := avgPath ha
  have hsum := T_add_le R (hb.sub (avgPath (h := h) ha)) (ha.sub hb)
  rw [add_comm, sub_add_sub_cancel] at hsum
  rw [mul_add, ← mul_assoc (√3) (√s)]
  exact hsum.trans (add_le_add (T_telescope R ha hh hR diff n) (T_error R ha hs hm))

/-- Recover T from square-root-L² differences, paying a logarithm
and an error floor set by the final averaging scale. -/
theorem T_of_diff [CompleteSpace E] (ha : Tpath a) {h A : ℝ}
    (hh : 0 < h) (hR : pathMass R * h ≤ 1)
    (diff : ∀ s, 0 < s → s ≤ h → lpNorm (tdiff s a) 2 volume ≤ A * √s)
    (n : ℕ) :
    T R a ≤ √3 * (lpNorm a 2 volume / √h + n * A +
      √(h / 2 ^ n) * lpNorm (deriv a) 2 volume) := by
  have hsum := T_add_le R (avgPath (h := h) ha) (ha.sub (avgPath (h := h) ha))
  rw [add_sub_cancel] at hsum
  rw [add_assoc, mul_add]
  exact hsum.trans (add_le_add (T_avg R ha hh hR)
    (T_sub_avg_of_diff R ha hh hR diff n))

/-- Convenience variant with same main bound for L² and differences. -/
theorem T_of_diff' [CompleteSpace E] (ha : Tpath a) {h A : ℝ}
    (hh : 0 < h) (hR : pathMass R * h ≤ 1)
    (l2 : lpNorm a 2 volume ≤ A * √h)
    (diff : ∀ s, 0 < s → s ≤ h → lpNorm (tdiff s a) 2 volume ≤ A * √s)
    (n : ℕ) :
    T R a ≤ √3 * ((1 + (n : ℝ)) * A +
      √(h / 2 ^ n) * lpNorm (deriv a) 2 volume) := by
  rw [add_mul, one_mul]
  exact (T_of_diff R ha hh hR diff n).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      ((div_le_iff₀ (Real.sqrt_pos.mpr hh)).mpr l2) le_rfl) le_rfl) (Real.sqrt_nonneg _))

theorem lpNorm_le_T' (ha : Tpath a) :
    lpNorm a 2 volume ≤ T R a * √((pathMass R)⁻¹) := by
  rw [Real.sqrt_inv, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr (pathMass_pos R)),
    mul_comm]
  exact sqrtMass_lpNorm_le_T R ha

/-- Converse to the bound for the root sum of squares of components,
with log loss and error floor. -/
theorem T_of_components {𝕜 : Type} [RCLike 𝕜] {u : ℝ → EuclideanSpace 𝕜 ι}
    (hu : Tpath u) (n : ℕ) :
    T R u ≤ √3 * ((1 + (n : ℝ)) * (√2 * √(∑ i, T R (fun t => u t i) ^ 2)) +
      √((pathMass R)⁻¹ / 2 ^ n) * lpNorm (deriv u) 2 volume) := by
  have c := pathMass_pos R
  refine T_of_diff' R hu (inv_pos.mpr c) (mul_inv_cancel₀ c.ne').le ?_ ?_ n
  · rw [mul_assoc]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr one_le_two))
    rw [← lp_components hu.memLp, mul_comm, ← rss_mul (Real.sqrt_nonneg _)]
    exact rss_mono (fun _ => lpNorm_nonneg) fun i =>
      (lpNorm_le_T' R (hu.component i)).trans (mul_comm ..).le
  · intro s hs _
    rw [← lp_components (hu.diff_path s).memLp, mul_right_comm, ← Real.sqrt_mul (by norm_num),
      ← rss_mul (Real.sqrt_nonneg _)]
    refine rss_mono (fun _ => lpNorm_nonneg) fun i => ?_
    have h := lp_diff_le_T R (hu.component i) s
    rw [abs_of_pos hs] at h
    exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
