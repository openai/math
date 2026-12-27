module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Omega
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson


namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric
open scoped ENNReal Topology

noncomputable section
namespace BSD.P3
namespace Potential

open InnerProductSpace

private theorem harmonic_pair {f : ℂ → EReal} (hf : Subharmonic f)
    (hg : Subharmonic (-f)) : HarmonicOnNhd (fun z => (f z).toReal) Set.univ := by
  have nb (z) : f z ≠ ⊥ := by
    intro h
    exact hg.ne_top z (by simp [h])
  have pf := hf.hasCurvature ⟨0, nb 0⟩
  have ng := (hg.hasCurvature ⟨0, by simp [hf.ne_top]⟩).neg
  rw [show -(fun z => ((-f) z).toReal) = (fun z => (f z).toReal) from by ext; simp] at ng
  obtain ⟨g,hh,eq⟩ := pf.hasHarmonicRep (fun z r _ sub => by
    refine le_antisymm ?_ ?_
    · rw [pf.eval_eq ng (isCompact_closedBall ..) sub, Mass.eval_neg, Mass.eval_ofMeasure]
      exact neg_nonpos.mpr measureReal_nonneg
    · rw [Mass.eval_ofMeasure]
      exact measureReal_nonneg)
  rw [AEOn, Measure.restrict_univ] at eq
  have fg : (fun z => (f z).toReal) = g := funext fun z =>
    tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_toReal_ap (nb z))
      (((continuousOn_univ.mp hh.continuousOn).tendsto z).mono_left (ap_le_nhds z))
      (eq.filter_mono (ap_le_ae z))
  exact fg.symm ▸ hh

/-- Poisson kernel expanded through first order on a circle centered at zero. -/
private lemma expansion {f : ℂ → ℝ} (hf : HarmonicOnNhd f Set.univ)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (bound : ∀ z, ‖z‖ = R → f z ≤ M) :
    ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ w : ℂ, ‖w‖ ≤ R / 2 →
      ‖f w - f 0 - L w‖ ≤ (4 * ‖w‖ ^ 2 / R ^ 2) * (2 * M - f 0) := by
  have hc := continuousOn_univ.mp hf.continuousOn
  have ig {g : ℂ → ℝ} (h : ContinuousOn g (sphere 0 R)) : Integrable g (circ 0 R) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_circ 0 hR.le)]
    exact h.integrableOn_compact (isCompact_sphere ..)
  have fn := ig hc.continuousOn
  have zn (z : ℂ) (hz : z ∈ sphere 0 R) : ‖z‖ = R := by simpa using hz
  have z0 : ∀ z ∈ sphere 0 R, z ≠ (0 : ℂ) :=
    fun z hz => norm_pos_iff.mp ((zn z hz).symm ▸ hR)
  have iG (w : ℂ) : Integrable (fun z ↦ (2 * w / z).re * f z) (circ 0 R) :=
    ig (by fun_prop (disch := exact z0))
  let L : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∫ z, (2 * w / z).re * f z ∂circ 0 R
      map_add' := by
        intro a b
        simp only [mul_add, add_div, Complex.add_re, add_mul]
        exact integral_add (iG a) (iG b)
      map_smul' := by
        intro r w
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp only [mul_smul_comm, smul_div_assoc, Complex.smul_re, smul_eq_mul, mul_assoc] }
  refine ⟨L, fun w hw => ?_⟩
  let K (z : ℂ) := ((z + w) / (z - w)).re
  have zw (z : ℂ) (hz : z ∈ sphere 0 R) : R / 2 ≤ ‖z - w‖ := calc
    _ ≤ ‖z‖ - ‖w‖ := by linarith [zn z hz]
    _ ≤ _ := norm_sub_norm_le ..
  have ne (z : ℂ) (hz : z ∈ sphere 0 R) : z - w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos hR) (zw z hz))
  have iK : Integrable (fun z => K z * f z) (circ 0 R) :=
    ig (by unfold K; fun_prop (disch := exact ne))
  have fw : (∫ z, K z * f z ∂circ 0 R) = f w := by
    rw [integral_circ (by unfold K; fun_prop)]
    convert (hf.mono (Set.subset_univ _)).circleAverage_re_herglotzRieszKernel_smul
      (show w ∈ ball 0 R by simpa using hw.trans_lt (half_lt_self hR)) using 2
    ext z
    simp [herglotzRieszKernel_def, K]
  have f0 : (∫ z, f z ∂circ 0 R) = f 0 := by
    rw [integral_circ hc.measurable]
    exact _root_.InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hf.mono (Set.subset_univ _))
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← f0, ← fw, ← integral_sub iK fn, ← integral_sub (iK.sub' fn) (iG w),
    show 2 * M = ∫ _z : ℂ, 2 * M ∂circ 0 R by simp,
    ← integral_sub (integrable_const _) fn, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (((integrable_const _).sub' fn).const_mul _)
  filter_upwards [ae_circ 0 hR.le] with z hz
  have diff : |K z - 1 - (2 * w / z).re| ≤ 4 * ‖w‖ ^ 2 / R ^ 2 := by
    unfold K
    rw [← Complex.one_re, ← Complex.sub_re, ← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    rw [show (z + w) / (z - w) - 1 - 2 * w / z = 2 * w ^ 2 / ((z - w) * z) by
          field_simp [z0 z hz, ne z hz]
          ring,
      norm_div, norm_mul, norm_mul, norm_pow, zn z hz, RCLike.norm_ofNat]
    calc
      _ ≤ 2 * ‖w‖ ^ 2 / (R/2 * R) := by gcongr; exact zw z hz
      _ = _ := by field_simp; ring
  have maj : |f z| ≤ 2 * M - f z := abs_le.mpr (by constructor <;> linarith [bound z (zn z hz)])
  rw [Real.norm_eq_abs]
  refine le_of_eq_of_le ?_ (mul_le_mul diff maj (abs_nonneg _) (by positivity))
  rw [← abs_mul]; congr 1; ring

open Asymptotics in
private theorem affine {f : ℂ → ℝ} (hf : HarmonicOnNhd f Set.univ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ z in comap norm atTop, f z ≤ C * ‖z‖)
    (w : ℂ) : f w = f 0 + fderiv ℝ f 0 w := by
  have lim : Tendsto (fun R : ℝ =>
      (4 * ‖w‖ ^ 2 / R) * (2 * C - f 0 / R)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 4 * ‖w‖ ^ 2)).div_atTop tendsto_id).mul
      (((tendsto_const_nhds (x := f 0)).div_atTop tendsto_id).const_sub (2 * C))
  suffices ‖f w - f 0 - fderiv ℝ f 0 w‖ ≤ 0 by
    rw [norm_le_zero_iff, sub_sub, sub_eq_zero] at this
    exact this
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_comap.mp h, eventually_gt_atTop (2 * ‖w‖)] with R hh hw
  have hR : 0 < R := lt_of_le_of_lt (by positivity) hw
  obtain ⟨L,hL⟩ := expansion hf hR (mul_nonneg hC hR.le)
    (fun z hz => by rw [← hz]; exact hh z hz)
  have deriv : HasFDerivAt f (LinearMap.toContinuousLinearMap L) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (n := 2) (by decide))
    apply isBigO_iff.mpr
    refine ⟨4 / R ^ 2 * (2 * (C * R) - f 0), ?_⟩
    filter_upwards [closedBall_mem_nhds (x := (0 : ℂ)) (half_pos hR)] with z hz
    rw [zero_add, norm_pow, norm_norm]
    exact (hL z (by simpa using hz)).trans (by apply le_of_eq; ring)
  rw [deriv.fderiv]
  refine (hL w (by linarith)).trans (le_of_eq ?_)
  field_simp


private theorem linear {f : ℂ → ℝ} (hf : HarmonicOnNhd f Set.univ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ z in comap norm atTop, f z ≤ C * ‖z‖)
    (w : ℂ) : f w ≤ f 0 + C * ‖w‖ := by
  by_cases hz : w = 0
  · simp [hz]
  rw [affine hf hC h w]
  refine add_le_add le_rfl ?_
  have lim : Tendsto (fun R : ℝ => C * ‖w‖ - f 0 / R) atTop (𝓝 (C * ‖w‖)) := by
    simpa using ((tendsto_const_nhds (x := f 0)).div_atTop tendsto_id).const_sub (C * ‖w‖)
  have nr (R : ℝ) (hR : 0 < R) : ‖R • w‖ = R * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.atTop_mul_const (norm_pos_iff.mpr hz)).eventually
      (eventually_comap.mp h)] with R hR hh
  specialize hh (R • w) (nr R hR)
  rw [nr R hR, affine hf hC h (R • w), map_smul, smul_eq_mul] at hh
  rw [le_sub_comm, div_le_iff₀ hR]
  linarith

private theorem constant {f : ℂ → ℝ} (hf : HarmonicOnNhd f Set.univ)
    (h : ∀ C : ℝ, 0 < C → ∀ᶠ z in comap norm atTop, f z ≤ C * ‖z‖)
    (w : ℂ) : f w = f 0 := by
  have c (z : ℂ) : f z ≤ f 0 := by
    have lim : Tendsto (fun C : ℝ => f 0 + C * ‖z‖) (𝓝[>] 0) (𝓝 (f 0)) := by
      have tid : Tendsto (fun C => C) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tid.mul_const ‖z‖).const_add (f 0)
    exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun C (hc : 0 < C) =>
      linear hf hc.le (h C hc) z)
  have := affine hf zero_le_one (h _ zero_lt_one)
  refine (c w).antisymm ?_
  have := this (-w)
  rw [map_neg] at this
  linarith [c (-w), affine hf zero_le_one (h _ zero_lt_one) w]

end Potential

public section
namespace Det

open Vol Jensen _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Potential

universe u
variable {P : Probe.{u}} [P.Saturated]

section
variable {X : Ban ℂ P} {f : ℂ → (X ⟶ X)}

theorem omega_sublinear (q : Growth)
    (h : ∀ (z : ℂ) t, 0 ≤ t → ocost (f z - 𝟙 _) (-t) ≤ ENNReal.ofReal (q (ell ‖z‖ + t)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ z in comap norm atTop,
      omegaCost (f z - 𝟙 _) 0 ≤ ENNReal.ofReal (ε * ‖z‖) := by
  obtain ⟨c,_,hc⟩ := (smooth q).ell_absorb (ε := ε / 14) (by positivity)
  rw [eventually_comap]
  filter_upwards [eventually_ge_atTop (14*c / ε)] with _ hlarge z rfl
  apply (omegaCost_le_massCost ..).trans
  calc
    _ ≤ 7 * ENNReal.ofReal ((smooth q) (ell ‖z‖)) := by
      gcongr
      refine massCost_le_iff.mpr (fun t ht => ?_)
      rw [zero_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact (h z t ht).trans (ENNReal.ofReal_le_ofReal (smooth_spec q (ell_nonneg _) ht))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hε] at hlarge
      specialize hc ‖z‖
      rw [abs_norm] at hc
      linarith

variable [∀ z, IsIso (f z)]
variable (hp : ∀ z, Pivot (f z)) (hf : Subharmonic (fun z => D (f z)))
variable (hg : Subharmonic (fun z => D (inv (f z))))

include hp

private theorem linear_upper {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ z in comap norm atTop, omegaCost (f z - 𝟙 _) 0 ≤ ENNReal.ofReal (C * ‖z‖)) :
    ∀ᶠ z in comap norm atTop, (D (f z)).toReal ≤ (40 * C) * ‖z‖ := by
  filter_upwards [h] with z hz
  rw [← EReal.coe_le_coe_iff, coe_toReal_D]
  apply (D_le_omega (hp z)).trans
  rw [EReal.coe_le_coe_iff, mul_assoc 40 C]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hz) (by norm_num)

include hf hg

private theorem harmonic :
    InnerProductSpace.HarmonicOnNhd (fun z => (D (f z)).toReal) Set.univ := by
  apply harmonic_pair hf
  have e : -(fun z => D (f z)) = (fun z => D (inv (f z))) := by
    ext z
    exact (Impl.D_inv (hp z)).symm
  exact e.symm ▸ hg

theorem D_affine_growth {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ z in comap norm atTop, omegaCost (f z - 𝟙 _) 0 ≤ ENNReal.ofReal (C * ‖z‖)) :
    ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ z, (D (f z)).toReal = (D (f 0)).toReal + L z := by
  refine ⟨(fderiv ℝ (fun z => (D (f z)).toReal) 0).toLinearMap, fun z => ?_⟩
  exact Potential.affine (harmonic hp hf hg) (C := 40*C) (by positivity) (linear_upper hp hC h) z

theorem D_sublinear
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in comap norm atTop,
      omegaCost (f z - 𝟙 _) 0 ≤ ENNReal.ofReal (ε * ‖z‖))
    (z : ℂ) : D (f z) = D (f 0) := by
  rw [← coe_toReal_D (f z), ← coe_toReal_D (f 0)]
  congr 1
  apply Potential.constant (harmonic hp hf hg)
  intro ε hε
  have e : 40 * (ε / 40) = ε := by ring
  simpa only [e] using linear_upper hp (C := ε / 40) (by positivity) (h _ (by positivity))

end

open Dyad

theorem L_const {X : Entire (Ban ℂ P)} {f : X ⟶ X} [IsIso f]
    (hf : NSeries (f - 𝟙 X)) (hg : NSeries (inv f - 𝟙 X))
    (h : ∃ q : Growth, ∀ (z : ℂ) t, 0 ≤ t →
      ocost ((Entire.eval z).map f - 𝟙 _) (-t) ≤ ENNReal.ofReal (q (ell ‖z‖ + t)))
    (hs : ∀ z : ℂ, Fast ((Entire.eval z).map f - 𝟙 _))
    (z w : ℂ) :
    L ((Entire.eval z).map f) = L ((Entire.eval w).map f) := by
  obtain ⟨q,hq⟩ := h
  have sub : Subharmonic (fun z => D (inv ((Entire.eval z).map f))) := by
    simp_rw [← Functor.map_inv]; exact hg.subharmonic
  have const := D_sublinear (f := fun z => (Entire.eval z).map f)
    (fun z => (hs z).nuclear) hf.subharmonic sub (omega_sublinear q hq)
  rw [L_eq_D_real (hs z), L_eq_D_real (hs w), const z, const w]

end Det
end
end BSD.P3

end
end OAI.NumberTheory.BirchSwinnertonDyer
