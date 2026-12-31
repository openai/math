module

public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import Mathlib.Analysis.Convolution
import OAI.Analysis.VectorCalculus.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Weak incompressibility

* `solenoidal_iff_coordDivergence`: for C¹ fields this amounts to `contDiff_coordDivergence u = 0`.
* `solenoidal_iff_sum_real`: characterization by moments against partials of
  **real** smooth tests. Convenient for changes of coefficients (`VectorCalculus.Solenoidal.mapVec`).
* `VectorCalculus.Solenoidal.coordDivergence_convolution`: mollification gives zero classical divergence.
* `solenoidal_of_tendstoLocallyUniformly`: pass to the limit.

All of these work both over real and over complex coefficients.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section

open Set Filter _root_.MeasureTheory
open scoped ContDiff

namespace VectorCalculus
open scoped FastVector FastNormed

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {u v : V d → V d 𝕜} {φ : V d → 𝕜}

/-! ## Testing and coordinates -/

theorem integrable_partialDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {u : V d → E} (hu : LocallyIntegrable u volume) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (i : Fin d) :
    Integrable (fun x => partialDeriv i φ x • u x) :=
  hu.integrable_smul_left_of_hasCompactSupport
    (contDiff_zero.mp (contDiff_partialDeriv hφ i (by rw [zero_add])))
      (hasCompactSupport_partialDeriv hc i)

theorem integral_sum_coord {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Fin d → X → V d 𝕜} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => ∑ i, f i x i) μ ∧
    (∫ x, ∑ i, f i x i ∂μ) = ∑ i, (∫ x, f i x ∂μ) i := by
  have hc (i : Fin d) : Integrable (fun x => f i x i) μ :=
    (EuclideanSpace.proj (𝕜 := 𝕜) i).integrable_comp (hf i)
  refine ⟨integrable_finsetSum _ (fun i _ => hc i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hc i)]
  exact Finset.sum_congr rfl (fun i _ => (EuclideanSpace.proj i).integral_comp_comm (hf i))

theorem integrable_dot_grad (hu : LocallyIntegrable u volume) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x => dot (u x) (grad φ x)) := by
  simp_rw [dot_comm (u _)]
  exact (integral_sum_coord (integrable_partialDeriv_smul hu hφ hc)).1

theorem integral_dot_grad_eq_sum (hu : LocallyIntegrable u volume) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    (∫ x, dot (u x) (grad φ x)) = ∑ i, (∫ x, partialDeriv i φ x • u x) i := by
  simp_rw [dot_comm (u _)]
  exact (integral_sum_coord (integrable_partialDeriv_smul hu hφ hc)).2

theorem Solenoidal.sum_real (hu : Solenoidal u) {ψ : V d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∑ i, (∫ x, partialDeriv i ψ x • u x) i = 0 := by
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  have hd : ContDiff ℝ ∞ (fun x => L (ψ x)) := L.contDiff.comp hψ
  have hk : HasCompactSupport (fun x => L (ψ x)) := hc.comp_left (map_zero L)
  have h := hu.eq _ hd hk
  rw [integral_dot_grad_eq_sum hu.loc (hd.of_le (by simp)) hk] at h
  have aux (i : Fin d) (x : V d) : partialDeriv i
    (fun y => L (ψ y)) x • u x = partialDeriv i ψ x • u x := by
    rw [partialDeriv_clm i L (hψ.differentiable (by simp) x)]
    exact IsScalarTower.algebraMap_smul 𝕜 _ _
  simpa only [aux] using h

private theorem smul_parts (z : 𝕜) (v : V d 𝕜) :
    z • v = RCLike.re z • v + (RCLike.I : 𝕜) • RCLike.im z • v := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 (RCLike.re z),
    ← IsScalarTower.algebraMap_smul 𝕜 (RCLike.im z), ← mul_smul, ← add_smul,
    mul_comm, RCLike.algebraMap_eq_ofReal, RCLike.re_add_im]

private theorem integral_parts (hu : LocallyIntegrable u volume) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (i : Fin d) :
    (∫ x, partialDeriv i φ x • u x) =
      (∫ x, partialDeriv i (fun y => RCLike.reCLM (φ y)) x • u x) +
      (RCLike.I : 𝕜) • (∫ x, partialDeriv i (fun y => RCLike.imCLM (φ y)) x • u x) := by
  have int (L : 𝕜 →L[ℝ] ℝ) : Integrable (fun x => partialDeriv i (fun y => L (φ y)) x • u x) :=
    integrable_partialDeriv_smul hu (L.contDiff.comp hφ) (hc.comp_left (map_zero L)) i
  have hi : Integrable (fun x =>
      (RCLike.I : 𝕜) • partialDeriv i (fun y => RCLike.imCLM (φ y)) x • u x) :=
    (int RCLike.imCLM).smul (RCLike.I : 𝕜)
  rw [← integral_smul, ← integral_add (int RCLike.reCLM) hi]
  apply integral_congr_ae
  filter_upwards with x
  have hd := hφ.differentiable one_ne_zero x
  rw [partialDeriv_clm _ _ hd, partialDeriv_clm _ _ hd]
  exact smul_parts _ _

/-- Characterization using only real tests (also for complex fields). -/
theorem solenoidal_iff_sum_real (hu : LocallyIntegrable u volume) :
    Solenoidal u ↔
      ∀ ψ : V d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∑ i, (∫ x, partialDeriv i ψ x • u x) i = 0 := by
  refine ⟨fun h _ => h.sum_real, fun h => ⟨hu, ?_⟩⟩
  intro φ hφ hc
  have hd : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  rw [integral_dot_grad_eq_sum hu hd hc]
  have zero (L : 𝕜 →L[ℝ] ℝ) : ∑ i, (∫ x, partialDeriv i (fun y => L (φ y)) x • u x) i = 0 :=
    h _ (L.contDiff.comp hφ) (hc.comp_left (map_zero L))
  simp only [integral_parts hu hd hc, PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, zero, smul_zero, add_zero]

/-! ## Classical divergence -/

theorem integral_smul_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V d → E} [NormedSpace 𝕜 E]
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (i : Fin d) :
    (∫ x, φ x • partialDeriv i f x) = - ∫ x, partialDeriv i φ x • f x := by
  symm
  rw [neg_eq_iff_eq_neg]
  exact integral_pair_partialDeriv (.lsmul 𝕜 𝕜) hφ hc (fun _ _ => hf.contDiffAt) i

theorem solenoidal_iff_coordDivergence (hu : ContDiff ℝ 1 u) :
    Solenoidal u ↔ coordDivergence u = 0 := by
  have eq {φ : V d → 𝕜} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      ∫ x, dot (u x) (grad φ x) = -∫ x, φ x * coordDivergence u x := by
    simp_rw [dot_comm (u _)]
    exact integral_grad_dot (hφ.of_le (by simp)) hc (fun _ _ => hu.contDiffAt)
  constructor
  · intro h
    have hd := (contDiff_coordDivergence hu (k := 0) (by simp)).continuous
    rw [← hd.ae_eq_iff_eq volume continuous_zero]
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hd.locallyIntegrable ?_
    intro ψ hψ hc
    let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
    have hψ' := L.contDiff.comp hψ
    have hc' := hc.comp_left (map_zero L)
    simpa [Function.comp_def, L, Algebra.smul_def]
      using ((eq hψ' hc').symm.trans (h.eq _ hψ' hc'))
  · exact fun h => ⟨hu.continuous.locallyIntegrable, fun _ hφ hc => by simp [eq hφ hc, h]⟩

/-! ## Algebra -/

namespace Solenoidal

theorem congr (hu : Solenoidal u) (h : u =ᵐ[volume] v) : Solenoidal v where
  loc := hu.loc.congr h
  eq φ hφ hc := by
    rw [← hu.eq φ hφ hc]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]

theorem zero : Solenoidal (0 : V d → V d 𝕜) where
  loc := locallyIntegrable_zero
  eq _ _ _ := by simp

theorem add (hu : Solenoidal u) (hv : Solenoidal v) : Solenoidal (u + v) where
  loc := hu.loc.add hv.loc
  eq φ hφ hc := by
    have hd : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    simp only [Pi.add_apply, dot_add_left]
    rw [integral_add (integrable_dot_grad hu.loc hd hc) (integrable_dot_grad hv.loc hd hc),
      hu.eq φ hφ hc, hv.eq φ hφ hc, add_zero]

theorem smul (hu : Solenoidal u) (c : 𝕜) : Solenoidal (c • u) where
  loc := hu.loc.smul c
  eq φ hφ hc := by
    simp only [Pi.smul_apply, dot_smul_left, integral_const_mul, hu.eq φ hφ hc, mul_zero]

theorem neg (hu : Solenoidal u) : Solenoidal (-u) := by
  simpa only [neg_smul, one_smul] using hu.smul (-1)

theorem sub (hu : Solenoidal u) (hv : Solenoidal v) : Solenoidal (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

theorem mapVec {𝕜' : Type} [RCLike 𝕜'] (hu : Solenoidal u) (L : 𝕜 →L[ℝ] 𝕜') :
    Solenoidal (fun x => VectorCalculus.mapVec L (u x)) := by
  have hl : LocallyIntegrable (fun x => VectorCalculus.mapVec L (u x)) volume := by
    intro x
    obtain ⟨s, hs, hi⟩ := hu.loc x
    exact ⟨s, hs, (VectorCalculus.mapVec L).integrable_comp hi⟩
  rw [solenoidal_iff_sum_real hl]
  intro ψ hψ hc
  have eqn (i : Fin d) :
      (∫ x, partialDeriv i ψ x • VectorCalculus.mapVec L (u x)) =
        VectorCalculus.mapVec L (∫ x, partialDeriv i ψ x • u x) := by
    simp_rw [← map_smul]
    exact (VectorCalculus.mapVec L).integral_comp_comm
      (integrable_partialDeriv_smul hu.loc (hψ.of_le (by simp)) hc i)
  simp only [eqn, mapVec_apply, ← map_sum, hu.sum_real hψ hc, map_zero]

theorem conjVec (hu : Solenoidal u) : Solenoidal (fun x => conjVec (u x)) :=
  hu.mapVec RCLike.conjCLE.toContinuousLinearMap

theorem reVec (hu : Solenoidal u) : Solenoidal (fun x => reVec 𝕜 (u x)) :=
  hu.mapVec RCLike.reCLM

theorem imVec (hu : Solenoidal u) : Solenoidal (fun x => imVec 𝕜 (u x)) :=
  hu.mapVec RCLike.imCLM

theorem ofRealVec {u : V d → V d} (hu : Solenoidal u) :
    Solenoidal (fun x => ofRealVec 𝕜 (u x)) :=
  hu.mapVec RCLike.ofRealCLM

end Solenoidal

/-! ## Limits -/

open scoped Topology
variable {ι : Type*} {p : Filter ι} {f : ι → V d → V d 𝕜}

/-- Pass to weak limits, tested against real smooth compactly supported functions. -/
theorem solenoidal_of_tendsto_integral [p.NeBot] (hu : LocallyIntegrable u volume)
    (hf : ∀ᶠ n in p, Solenoidal (f n))
    (lim : ∀ ψ : V d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ x, ψ x • f n x) p (𝓝 (∫ x, ψ x • u x))) :
    Solenoidal u := by
  rw [solenoidal_iff_sum_real hu]
  intro ψ hψ hc
  have each (i : Fin d) :
      Tendsto (fun n => (∫ x, partialDeriv i ψ x • f n x) i) p
        (𝓝 ((∫ x, partialDeriv i ψ x • u x) i)) :=
    ((EuclideanSpace.proj i).continuous.tendsto _).comp
      (lim _ (contDiff_partialDeriv hψ i (by simp)) (hasCompactSupport_partialDeriv hc i))
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ (fun i _ => each i))
    tendsto_const_nhds (hf.mono fun _ h => h.sum_real hψ hc)

theorem solenoidal_of_tendstoLocallyUniformly [p.NeBot] (hu : LocallyIntegrable u volume)
    (hf : ∀ᶠ n in p, Solenoidal (f n))
    (lim : TendstoLocallyUniformly f u p) : Solenoidal u := by
  apply solenoidal_of_tendsto_integral hu hf
  intro ψ hψ hc
  have hi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt hε (∫ x, ‖ψ x‖)
  have conv := tendstoLocallyUniformly_iff_forall_isCompact.mp lim _ hc
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.mp conv δ hδ] with n hn h
  rw [dist_comm, dist_eq_norm_sub, ← integral_sub
    (hu.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)
    (hn.loc.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)]
  refine lt_of_le_of_lt ?_ hlt
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.norm.mul_const δ)
  filter_upwards with x
  rw [← smul_sub, norm_smul, ← dist_eq_norm_sub]
  by_cases hx : x ∈ tsupport ψ
  · exact mul_le_mul_of_nonneg_left (h x hx).le (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-! ## Mollification -/

open scoped Convolution

section

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G)
    {g : V d → E} {h : V d → F}

theorem partialDeriv_convolution_right (hg : LocallyIntegrable g volume) (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (i : Fin d) :
    partialDeriv i (g ⋆[L] h) = g ⋆[L] (partialDeriv i h) := by
  funext x
  rw [partialDeriv_eq_of_hasFDerivAt (hc.hasFDerivAt_convolution_right L hg hh x) i]
  exact convolution_precompR_apply L hg (hc.fderiv ℝ) (hh.continuous_fderiv one_ne_zero) _ _

theorem partialDeriv_convolution_left (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hh : LocallyIntegrable h volume) (i : Fin d) :
    partialDeriv i (g ⋆[L] h) = (partialDeriv i g) ⋆[L] h := by
  rw [← convolution_flip, partialDeriv_convolution_right _ hh hg hc, convolution_flip]

end

open ContinuousLinearMap (lsmul)

private theorem partialDeriv_test {ψ : V d → ℝ} (i : Fin d) (x y : V d) :
    partialDeriv i (fun z => -ψ (x - z)) y = partialDeriv i ψ (x - y) := by
  rw [partialDeriv_neg, neg_eq_iff_eq_neg]
  simpa [sub_eq_add_neg, partialDeriv_comp_add_left] using
    partialDeriv_comp_smul i (fun z => ψ (x + z)) (-1) y

/-- Compact mollification has zero classical divergence, by testing with the
reflected kernel. -/
theorem Solenoidal.coordDivergence_convolution (hu : Solenoidal u) {ψ : V d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    coordDivergence (ψ ⋆[lsmul ℝ ℝ] u) = 0 := by
  funext x
  have hd : ContDiff ℝ ∞ (fun y => -ψ (x - y)) :=
    (hψ.comp (contDiff_const.sub contDiff_id)).neg
  have hk : HasCompactSupport (fun y => -ψ (x - y)) :=
    (hc.comp_homeomorph (Homeomorph.subLeft x)).neg
  have eqn := hu.sum_real hd hk
  simp_rw [partialDeriv_test] at eqn
  simp only [coordDivergence, partialDeriv_convolution_left _ (hψ.of_le (by simp)) hc hu.loc,
    convolution_lsmul_swap]
  exact eqn

end VectorCalculus

end

end OAI.Analysis
