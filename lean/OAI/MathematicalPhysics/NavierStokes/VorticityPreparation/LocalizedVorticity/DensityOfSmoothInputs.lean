module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.FluxVolterraEquation
import OAI.Analysis.HeatKernel.BoundedUniformContinuity
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Basic
import OAI.Analysis.HeatKernel.Vector
import OAI.Analysis.IncompressibleFlow.Vorticity.Limit.RescaledLimit
import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicDuhamel
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Density of smooth inputs; reality

This file also checks reality of solutions for real data by conjugation
and uniqueness. See the last section.

## Weak packets

These are the continuous solenoidal packet inputs of Paper I. For the approximation
by smooth packets, mollify and shrink back to the original support radius. Convergence
is uniform: only continuous fields, even across the support boundary, are used here.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set _root_.MeasureTheory Filter Metric
open scoped Topology ContDiff Convolution
open scoped FastVector Analysis.NormEstimates.FastNormed
open ContinuousLinearMap (lsmul)

namespace VorticityPreparation.LocalizedVorticity

variable {r : ℝ} {f : VF}

/-- Enlarge the argument of a mollified packet just enough to preserve the
support constraint. -/
private def smooth (r : ℝ) (f : VF) (b : ContDiffBump (0 : R3)) (x : R3) : C3 :=
  (b.normed volume ⋆[lsmul ℝ ℝ] f) ((1 + b.rOut / r) • x)

private theorem smooth_dist (hf : WeakPacket r f) (b : ContDiffBump (0 : R3))
    {x : R3} {z : C3} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ y ∈ ball ((1 + b.rOut / r) • x) b.rOut, dist (f y) z ≤ ε) :
    dist (smooth r f b x) z ≤ ε :=
  dist_convolution_le hε b.support_normed_eq.subset b.nonneg_normed b.integral_normed
    hf.cont.aestronglyMeasurable h

private theorem smooth_isPacket (hf : WeakPacket r f) (hr : 0 < r)
    (b : ContDiffBump (0 : R3)) : IsPacket r (smooth r f b) where
  toSol := by
    have hd : ContDiff ℝ ∞ (b.normed volume) := b.contDiff_normed
    have hc : HasCompactSupport (b.normed volume) := b.hasCompactSupport_normed
    have h : Sol (b.normed volume ⋆[lsmul ℝ ℝ] f) :=
      ⟨hc.contDiff_convolution_left _ hd hf.div.loc, hf.div.coordDivergence_convolution hd hc⟩
    exact h.comp_smul _
  supp {x} hx := by
    apply dist_le_zero.mp
    apply smooth_dist hf b le_rfl
    intro y hy
    apply dist_le_zero.mpr
    apply hf.supp
    have hpos : 0 < 1 + b.rOut / r := add_pos zero_lt_one (div_pos b.rOut_pos hr)
    have hlarge : r + b.rOut < ‖(1 + b.rOut / r) • x‖ := by
      have hscale : (1 + b.rOut / r) * r = r + b.rOut := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne']
      rw [norm_smul, Real.norm_of_nonneg hpos.le, ← hscale]
      exact mul_lt_mul_of_pos_left hx hpos
    rw [mem_ball, dist_comm, dist_eq_norm_sub] at hy
    have hsmall := (norm_sub_norm_le _ _).trans_lt hy
    linarith only [hlarge, hsmall]

private theorem approx_step (hf : WeakPacket r f) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsPacket r g ∧ ∀ x, dist (f x) (g x) ≤ ε := by
  have hc : HasCompactSupport f :=
    .of_support_subset_isCompact (isCompact_closedBall 0 r) hf.supp.support
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf.cont) ε hε
  let b : ContDiffBump (0 : R3) :=
    ⟨δ / 2 / 2, δ / 2, half_pos (half_pos hδ), half_lt_self (half_pos hδ)⟩
  have hp := smooth_isPacket hf hr b
  refine ⟨_, hp, fun x => ?_⟩
  rcases lt_or_ge r ‖x‖ with hx | hx
  · rw [hp.supp hx, hf.supp hx, dist_self]
    exact hε.le
  rw [dist_comm]
  apply smooth_dist hf b hε.le
  intro y hy
  have hpos := (div_pos b.rOut_pos hr).le
  have hdist : dist ((1 + b.rOut / r) • x) x ≤ b.rOut := by
    rw [dist_eq_norm_sub, add_smul, one_smul, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left hx hpos).trans_eq (div_mul_cancel₀ _ hr.ne')
  have hsum : b.rOut + b.rOut = δ := add_halves _
  have hxy : dist y x < δ := (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (mem_ball.mp hy) hdist).trans_eq hsum)
  exact (hu hxy).le

public theorem IsPacket.weak (hf : IsPacket r f) : WeakPacket r f :=
  ⟨hf.smooth.continuous, (solenoidal_iff_coordDivergence
    (hf.smooth.of_le (by simp))).mpr hf.div, hf.supp⟩

namespace WeakPacket

variable {g : VF}

public theorem add (hf : WeakPacket r f) (hg : WeakPacket r g) : WeakPacket r (f + g) :=
  ⟨hf.cont.add hg.cont, hf.div.add hg.div, fun {_} hx => by
    rw [Pi.add_apply, hf.supp hx, hg.supp hx, add_zero]⟩

public theorem sub (hf : WeakPacket r f) (hg : WeakPacket r g) : WeakPacket r (f - g) :=
  ⟨hf.cont.sub hg.cont, hf.div.sub hg.div, hf.supp.sub hg.supp⟩

public theorem smul (hf : WeakPacket r f) (c : ℂ) : WeakPacket r (c • f) :=
  ⟨hf.cont.const_smul c, hf.div.smul c, fun {_} hx => by
    rw [Pi.smul_apply, hf.supp hx, smul_zero]⟩

public theorem closed {f : ℕ → VF}
    (hf : ∀ n, WeakPacket r (f n)) (h : TendstoUniformly f g atTop) : WeakPacket r g := by
  have hc := h.continuous (Eventually.of_forall (fun n => (hf n).cont)).frequently
  exact ⟨hc,
    solenoidal_of_tendstoLocallyUniformly hc.locallyIntegrable
      (Eventually.of_forall fun n => (hf n).div) h.tendstoLocallyUniformly,
    fun {x} hx => tendsto_nhds_unique_of_eventuallyEq (h.tendsto_at x) tendsto_const_nhds
      (Eventually.of_forall fun n => (hf n).supp hx)⟩

/-- Approximation by smooth packets, preserving the radius. -/
public theorem approx (hf : WeakPacket r f) (hr : 0 < r) :
    ∃ g : ℕ → VF, (∀ n, IsPacket r (g n)) ∧ TendstoUniformly g f atTop := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg he using fun n => approx_step hf hr (hu n)
  refine ⟨g, hg, Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)⟩
  exact (hlim.eventually (gt_mem_nhds hε)).mono fun n hn x => (he n x).trans_lt hn

end WeakPacket

end VorticityPreparation.LocalizedVorticity

/-! ## Density for environmental velocities

To reduce bounded measurable inputs to right continuous, hold through
small time gaps (Lusin sampling, as used elsewhere to handle measurable time
dependence). Then spatial heat smoothing preserves periodicity, divergence
and norm bound.
-/

namespace VorticityPreparation.LocalizedVorticity.Flux

section
open Limit

variable {a b L A : ℝ}

private abbrev Y := BUC 1 R3 C3

private theorem heat_sample {u : ℝ → Y} (hu : BRCOn u (Icc a b))
    (hper : ∀ t ∈ Icc a b, IsPer L ⇑(u t))
    (hd : ∀ t ∈ Icc a b, coordDivergence (u t) = 0) (hb : ∀ t ∈ Icc a b, ‖u t‖ ≤ A)
    {ε : ℝ} (hp : 0 < ε) :
    let w t := heat (ε : ℂ) (u t)
    CxRPer ∞ L w (Icc a b) ∧ (∀ t ∈ Icc a b, coordDivergence (w t) = 0) ∧
      (∀ t ∈ Icc a b, bcNorm 1 (w t) ≤ A) := by
  have hz : 0 < RCLike.re (ε : ℂ) := by simpa
  refine ⟨cxRPer_infty_iff.mpr fun k => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine (CxRPer.of_buc (hu.map (heatBUC 1 k (ε : ℂ))) ?_).congr
      (fun t _ => (coe_heatBUC k hz (u t)).symm)
    intro t ht
    rw [coe_heatBUC k hz]
    intro i x
    simp only [heat, ite_eq_right (by exact_mod_cast hp.ne' : (ε : ℂ) ≠ 0), convolution,
      add_sub_right_comm x, hper t ht i]
  · exact Solenoidal.coordDivergence_heat
      ((solenoidal_iff_coordDivergence (u t).bc.contDiff).mpr (hd t ht)) hz le_top
      (memLp_top_of_bound (u t).continuous.aestronglyMeasurable _
        (.of_forall (u t).norm_apply_le))
  · beta_reduce
    rw [← coe_heatBUC 1 hz]
    let T : Y →L[ℂ] Y := heatBUC 1 1 (ε : ℂ)
    exact (T.le_of_opNorm_le
      (norm_heatBUC_ofReal_le (𝕜 := ℂ) (d := 3) (E := C3) 1 hp.le) (u t)).trans
      ((one_mul _).trans_le (hb t ht))

/-- Approximate the environment by smoother velocities, preserving the bound. -/
public theorem approx_env
    {v : ℝ → VF} (hL : 0 < L) (hab : a ≤ b)
    (hv : MeasPer 1 L v (Icc a b)) (hdiv : ∀ t ∈ Icc a b, coordDivergence (v t) = 0)
    (hb : ∀ t ∈ Icc a b, bcNorm 1 (v t) ≤ A) :
    ∃ w : ℕ → ℝ → VF, (∀ n, CxRPer ∞ L (w n) (Icc a b)) ∧
      (∀ n, ∀ t ∈ Icc a b, coordDivergence (w n t) = 0) ∧
      (∀ n, ∀ t ∈ Icc a b, bcNorm 1 (w n t) ≤ A) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), TendstoUniformly (fun n => w n t) (v t) atTop := by
  obtain ⟨u, hu, he⟩ := hv.exists_buc hL measurableSet_Icc
  -- Only need the trivial record; extract samples eventually exact a.e.
  let p : Record (Icc a b) := ⟨⊤, inferInstance, le_top⟩
  obtain ⟨K, hc, -, hae⟩ := p.extract ((sample_of hab).and (sample_brcOn hab hu))
  have hσ n := (hc n).1.time
  obtain ⟨ε, -, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have w n := heat_sample (hc n).2
    (fun t ht => (he _ (hσ n ht)).symm ▸ hv.per _ (hσ n ht))
    (fun t ht => (he _ (hσ n ht)).symm ▸ hdiv _ (hσ n ht))
    (fun t ht => show bcNorm 1 (u (peg (K n) t)) ≤ A from
      (he _ (hσ n ht)).symm ▸ hb _ (hσ n ht))
    (hp n)
  refine ⟨_, fun n => (w n).1, fun n => (w n).2.1, fun n => (w n).2.2, ?_⟩
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t ha ht
  have h := (ha ht).eventually (p.peg t)
  rw [← he t ht]
  have conv : Tendsto (fun n => heatBUC 1 1 (ε n : ℂ) (u t)) atTop (𝓝 (u t)) :=
    (Chamber.heat_small (𝕜 := ℂ) (u t)).comp (tendsto_nhdsWithin_iff.mpr ⟨hε, .of_forall hp⟩)
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [h, Metric.tendsto_nhds.mp conv δ hδ] with n hn hc x
  rw [Function.comp_apply, hn, ← coe_heatBUC 1 (by simpa using hp n), dist_comm]
  exact (BUC.dist_apply_le ..).trans_lt hc

end

/-! ## Reality of the solutions

Real inputs and viscosity: the solution is real because conjugation
commutes through the integral equation (and there is uniqueness).
Use conjugation as a real-linear equivalence; this lets us conjugate
curls and Bochner integrals even without regularity hypotheses. -/

open Chamber
open scoped ComplexConjugate

private def J : V 3 ℂ ≃L[ℝ] V 3 ℂ where
  __ := conjVec
  invFun := conjVec
  left_inv := conjVec_conjVec
  right_inv := conjVec_conjVec
  continuous_invFun := conjVec.continuous

private theorem j_apply (v : V 3 ℂ) (i) : J v i = conj (v i) := rfl

private theorem j_curl (f : VF) (x : R3) : curl (J ∘ f) x = J (curl f x) := by
  have h i : partialDeriv i (J ∘ f) x = J (partialDeriv i f x) := by
    rw [partialDeriv, J.comp_fderiv]; rfl
  ext i : 1
  fin_cases i <;> simp [curl, h, j_apply]

private theorem j_cross (u v : V 3 ℂ) : J (cross u v) = cross (J u) (J v) :=
  conjVec_cross u v

private theorem j_bs (L : ℝ) (f : VF) (x : R3) :
    biotSavart L (J ∘ f) x = J (biotSavart L f x) := by
  have h (g : Fin 3 → ℝ) :
      J (WithLp.toLp 2 fun i => RCLike.ofReal (g i)) =
        (WithLp.toLp 2 fun i => RCLike.ofReal (g i)) :=
    conjVec_ofRealVec (𝕜 := ℂ) _
  simp only [biotSavart, ← J.integral_comp_comm, j_cross, h, Function.comp_apply]

private theorem real_iff {f : VF} : RealVF f ↔ J ∘ f = f := by
  simp only [RealVF, ← conjVec_eq_iff_im, funext_iff, Function.comp_apply]; rfl

variable {ν : ℝ → ℂ} {a b L : ℝ}

private theorem j_heat (hν : parabolic ν) (hr : ∀ t, (ν t).im = 0)
    (hab : a ≤ b) (f : VF) :
    heat (Chamber.elapsed ν b a) (J ∘ f) = J ∘ heat (Chamber.elapsed ν b a) f := by
  rcases hab.eq_or_lt with e | h
  · simp [e, heat_zero]
  have v : Chamber.Visc ν (Icc a b) := hν.mono (subset_univ _)
  have hp : 0 < (Chamber.elapsed ν b a).re := v.diffusive.pos_elapsed h
  have hi : Complex.imCLM (Chamber.elapsed ν b a) = 0 := by
    rw [Chamber.elapsed, ← Complex.imCLM.intervalIntegral_comp_comm (v.diffusive.iv hab)]
    simp [hr]
  have ht : (RCLike.ofReal (Chamber.elapsed ν b a).re : ℂ) =
    Chamber.elapsed ν b a := Complex.ext rfl hi.symm
  rw [← ht, heat_ofReal hp, heat_ofReal hp]
  funext x
  simp only [Function.comp_apply, heat, ite_eq_right hp.ne', convolution_lsmul,
    ← J.integral_comp_comm, map_smul]

private theorem mirror (hν : parabolic ν) (hr : ∀ t, (ν t).im = 0)
    {v w : ℝ → VF} (hw : Solution L ν v w (Icc a b)) :
    Solution L ν (fun t => J ∘ v t) (fun t => J ∘ w t) (Icc a b) := by
  have e {s t} (h : s ≤ t) (x) :
      curl (heat (Chamber.elapsed ν t s) (fun y => cross ((J ∘ v s) y) ((J ∘ w s) y))) x =
        J (curl (heat (Chamber.elapsed ν t s) (fun y => cross (v s y) (w s y))) x) := by
    rw [← j_curl, ← j_heat hν hr h]
    simp only [Function.comp_def, j_cross]
  refine ⟨J.continuous.comp_continuousOn hw.cont, fun t ht => (hw.per t ht).comp J,
    fun t ht => (hw.div t ht).conjVec, ?_⟩
  intro s hs t ht h x
  obtain ⟨eq, hi⟩ := hw.eqn s hs t ht h x
  dsimp only
  constructor
  · rw [← Chamber.elapsed, j_heat hν hr h]
    rw [Function.comp_apply, Function.comp_apply, eq, map_add]
    rw [Chamber.elapsed, add_right_inj]
    simp only [intervalIntegral.integral_of_le h, ← J.integral_comp_comm]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    exact fun r hm => (e hm.2 x).symm
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
    refine (J.toContinuousLinearMap.integrable_comp hi.1).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hm
    exact (e hm.2 x).symm

public theorem real [KernelTheory] (m : Mode) {H w : ℝ → VF}
    (hL : 0 < L) (hab : a ≤ b) (hν : parabolic ν)
    (hH : MeasPer 0 L H (Icc a b))
    (hw : Solution L ν (velocity m L H w) w (Icc a b))
    (hn : ∀ t, (ν t).im = 0) (hr : ∀ t ∈ Icc a b, RealVF (H t)) (ha : RealVF (w a)) :
    ∀ t ∈ Icc a b, RealVF (w t) := by
  intro t ht
  let z s := J ∘ w s
  suffices hz : Solution L ν (velocity m L H z) z (Icc a b) from
    real_iff.mpr (unique m hL hab hν hH hz hw (real_iff.mp ha) ht)
  refine (mirror hν hn hw).congr ordConnected_Icc ?_
  intro s hs
  funext x
  have he : J (H s x) = H s x := congrFun (real_iff.mp (hr s hs)) x
  cases m <;> simp [velocity, induced, z, j_bs, he]

end VorticityPreparation.LocalizedVorticity.Flux

end

end OAI.MathematicalPhysics.NavierStokes
