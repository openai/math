module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# ADM flux of a leading profile

Suppose that, after subtracting the Euclidean metric and
rescaling to extract the would-be leading term, the data
converge locally in C¹ at each point of the sphere.
Then the ADM four-momentum limit exists and equals
the radius-one flux of the limiting profile. This file
also gives scalar homogeneity and smooth dependence on
parameters for the radius-one flux and checks calibration
for a pure mass term.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ADMFlux

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix

open Set Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

@[expose] public section
open SmoothBranching SmoothBranching.Extensions

/-- Extraction of the would-be next-to-leading order term at length R.
The second fundamental form takes an extra power of length. -/
def extract (D : Data) (R : ℝ) : Data :=
  fun y => (R • (D.h (R • y) - 1), R^2 • D.k (R • y))

/-- Local C¹ convergence to a profile, at each point of
the unit sphere (joint limit for values and first derivatives
as R→∞ and argument tends to the point). -/
def HasProfile (D H : Data) : Prop :=
  TendsCOn 1 atTop (extract D) H {y | rad y = 1}

def rest (m : ℝ) : Data :=
  fun y => ((2*m / rad y) • 1, 0)

def IsRest (D : Data) (m : ℝ) : Prop :=
  ∀ n, rad n = 1 → D =ᶠ[𝓝 n] rest m

def energy (n : V 3) (D : V 3 →L[ℝ] Mat 3 3) : ℝ :=
  (fun i => ∑ j, (D (Pi.single j 1) i j - D (Pi.single i 1) j j)) ⬝ᵥ n

def momentum (n : V 3) (k : Mat 3 3) : V 3 :=
  (k.trace • 1 - k) *ᵥ n

lemma flux (D : Data) (R : ℝ) : D.admFlux R =
    tx (R^2 / (16 * π) * ∫ n, energy n (fderiv ℝ D.h (R • n)) ∂roundArea 3)
      ((R^2 / (8 * π)) • ∫ n, momentum n (D.k (R • n)) ∂roundArea 3) :=
  rfl

lemma energy_smul (n : V 3) (D : V 3 →L[ℝ] Mat 3 3) (L : ℝ) :
    energy n (L • D) = L • energy n D := by
  simp only [energy, smul_apply, Matrix.smul_apply, ← smul_sub, ← Finset.smul_sum,
    ← smul_dotProduct]
  rfl

lemma momentum_smul (n : V 3) (k : Mat 3 3) (L : ℝ) :
    momentum n (L • k) = L • momentum n k := by
  rw [momentum, momentum, Matrix.trace_smul, smul_eq_mul, mul_smul, ← smul_sub,
    Matrix.smul_mulVec]

lemma flux_smul (D : Data) (R L : ℝ) :
    Data.admFlux (L • D) R = L • D.admFlux R := by
  rw [flux, flux, ← tx_smul, show Data.h (L • D) = L • D.h from rfl,
    show Data.k (L • D) = L • D.k from rfl, fderiv_const_smul_field]
  simp only [Pi.smul_apply, energy_smul, momentum_smul, integral_smul, smul_eq_mul,
    integral_const_mul, mul_left_comm _ L, smul_comm _ L]

lemma flux_extract (D : Data) (R : ℝ) :
    (extract D R).admFlux 1 = D.admFlux R := by
  have hh : (extract D R).h = R • (fun y => D.h (R • y) - 1) := rfl
  have hk (y) : (extract D R).k y = R^2 • D.k (R • y) := rfl
  rw [flux, flux, hh, fderiv_const_smul_field]
  simp only [one_pow, one_smul, Pi.smul_apply, fderiv_sub_const, fderiv_comp_smul,
    smul_smul, ← sq, energy_smul, hk, momentum_smul, integral_smul, smul_eq_mul,
    integral_const_mul, ← mul_assoc, one_div_mul_eq_div]

lemma cd_energy (p : V 3 × (V 3 →L[ℝ] Mat 3 3)) :
    ContDiffAt ℝ ∞ (Function.uncurry energy) p := by
  unfold Function.uncurry energy
  refine ContDiffAt.dotProduct (contDiffAt_pi.mpr fun _ => ContDiffAt.sum fun _ _ => ?_)
    contDiffAt_fst
  exact ((contDiffAt_snd.clm_apply contDiffAt_const).matrix_elem _ _).sub
    ((contDiffAt_snd.clm_apply contDiffAt_const).matrix_elem _ _)

lemma cd_momentum (p : V 3 × Mat 3 3) :
    ContDiffAt ℝ ∞ (Function.uncurry momentum) p := by
  have h : ContDiffAt ℝ ∞ (fun q : V 3 × Mat 3 3 => q.2.trace) p :=
    ContDiffAt.sum fun i _ => contDiffAt_snd.matrix_elem i i
  exact ((h.smul contDiffAt_const).sub contDiffAt_snd).matrix_mulVec contDiffAt_fst

lemma cd_flux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Data} {w : E} (hc : ∀ n, rad n = 1 →
      ContDiffAt ℝ ∞ (Function.uncurry f) (w,n)) :
    ContDiffAt ℝ ∞ (fun w => (f w).admFlux 1) w := by
  simp only [flux, one_smul]
  rw [← Measure.restrict_eq_self_of_ae_mem
    (Round.ae_unit (n := 3) : ∀ᵐ n ∂roundArea 3, n ∈ {n | rad n = 1})]
  refine ContDiffAt.tx (contDiffAt_const.mul ?_) (contDiffAt_const.fun_smul ?_)
  all_goals refine contDiffAt_setIntegral_compact (isCompact_rad_eq 1) ?_ (by simp)
  · intro n hn
    have h : ContDiffAt ℝ ∞ (Function.uncurry (fun q : E × V 3 => (f q.1).h)) ((w,n),n) :=
      without_expected_type (hc n hn).fst.comp ((w,n),n) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact without_expected_type
      (cd_energy _).comp (w,n) (contDiffAt_snd.prodMk (h.fderiv contDiffAt_snd le_rfl))
  · exact fun n hn => without_expected_type
      (cd_momentum _).comp (w,n) (contDiffAt_snd.prodMk (hc n hn).snd)

lemma IsRest.energy_eq {D : Data} {m : ℝ} (h : IsRest D m)
    {n : V 3} (hn : rad n = 1) : energy n (fderiv ℝ D.h n) = 4*m := by
  have hp : 0 < rad n := by rw [hn]; exact zero_lt_one
  have hu := rad_pos_iff.mp hp
  have hd : HasDerivAt (fun r => 2*m/r) (-(2*m)) (rad n) := by
    simpa only [div_eq_mul_inv, hn, one_pow, inv_one, mul_neg_one]
      using (hasDerivAt_inv hp.ne').const_mul (2*m)
  have hg := ((hd.comp_hasFDerivAt n (differentiableAt_rad hu).hasFDerivAt).smul_const
    (1 : Mat 3 3)).congr_of_eventuallyEq (f₁ := D.h)
      ((h n hn).mono fun _ hy => congrArg Prod.fst hy)
  suffices energy n (fderiv ℝ D.h n) = ((4*m) • n) ⬝ᵥ n by
    rw [this, smul_dotProduct, rad_eq_one.mp hn, smul_eq_mul, mul_one]
  rw [energy, hg.fderiv]
  congr 1
  funext i
  rw [Finset.sum_sub_distrib]
  simp [fderiv_rad hu, dir_eq hn, dotProduct_single, Matrix.one_apply]
  ring

lemma IsRest.flux_eq {D : Data} {m : ℝ} (h : IsRest D m) :
    D.admFlux 1 = tx m 0 := by
  have he : (fun n => energy n (fderiv ℝ D.h n)) =ᵐ[roundArea 3] fun _ => 4*m :=
    Round.ae_unit.mono fun _ => h.energy_eq
  have hp : (fun n => momentum n (D.k n)) =ᵐ[roundArea 3] fun _ => 0 := by
    filter_upwards [Round.ae_unit] with n hn
    rw [momentum, show D.k n = 0 from congrArg Prod.snd (h n hn).eq_of_nhds,
      Matrix.trace_zero, zero_smul, sub_zero, Matrix.zero_mulVec]
  simp only [flux, one_pow, one_smul, integral_congr_ae he, integral_congr_ae hp]
  rw [integral_const, integral_zero, Round.area_three_real, smul_eq_mul, smul_zero]
  congr 1
  field_simp
  ring

/-! ## Passing to the limit -/

lemma limit_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → V 3 → F} {g : V 3 → F} (h : TendsCOn 0 atTop f g {n | rad n = 1}) :
    Tendsto (fun r => ∫ n, f r n ∂roundArea 3) atTop (𝓝 (∫ n, g n ∂roundArea 3)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let k := ε/2/(4*π)
  have hK := isCompact_rad_eq (n := 3) 1
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.tendstoUniformlyOn hK)
      k (by unfold k; positivity),
    h.eventually_contDiffOn hK le_rfl (by simp)] with r he hc
  rw [dist_comm, dist_eq_norm_sub, ← integral_sub
    (Round.integrable h.contDiffOn.continuousOn) (Round.integrable hc.continuousOn)]
  refine (norm_integral_le_of_norm_le_const (C := k) ?_).trans_lt ?_
  · exact Round.ae_unit.mono fun n hn => by rw [← dist_eq_norm_sub]; exact (he n hn).le
  · rw [Round.area_three_real, div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hε

lemma HasProfile.adm {D H : Data} (h : HasProfile D H) : D.HasADM (H.admFlux 1) := by
  have he := limit_integral
    (f := fun r y => energy y (fderiv ℝ (extract D r).h y))
    (g := fun y => energy y (fderiv ℝ H.h y))
    (fun n hn => (tendsCAt_id.prodMk ((h n hn).fst.fderiv_right (by simp))).andThen
      ((cd_energy _).of_le (by simp)).tendsCAt)
  have hp := limit_integral
    (f := fun r y => momentum y ((extract D r).k y)) (g := fun y => momentum y (H.k y))
    (fun n hn => (tendsCAt_id.prodMk ((h n hn).snd.of_le (by simp))).andThen
      ((cd_momentum _).of_le (by simp)).tendsCAt)
  apply Tendsto.congr (flux_extract D)
  simp only [flux, one_smul]
  exact ((txCLE 3).continuous.tendsto _).comp
    ((tendsto_const_nhds.mul he).prodMk_nhds (tendsto_const_nhds.smul hp))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ADMFlux
