module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Source.Source

/-!
# Analytic parametrization of the auxiliary curve

Our sign convention gives y(z) ~ z⁻³ (positive leading term).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L

open BSD.Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Filter Topology
open Complex (I)

/-- Positive square side for E 1. -/
def period : ℝ := (E 1).period / 2

/-- Diagonal half-side generator for E4. -/
def nu : ℂ := period / (1+I)

/-- Covolume of νℤ[i]. -/
def area : ℝ := period^2 / 2

theorem period_pos : 0 < period := half_pos (E 1).period_pos

theorem area_pos : 0 < area := half_pos (sq_pos_of_pos period_pos)

theorem area_eq : area = ‖nu‖^2 := by
  simp only [nu, Complex.sq_norm, Complex.normSq_div, Complex.normSq_ofReal]
  norm_num [Complex.normSq_apply, area, pow_two]

theorem nu_ne : nu ≠ 0 := by
  intro e
  have := area_pos
  simp [area_eq, e] at this

def vent : E4.LieOver ℂ := (dtOver w4 ℂ).symm (-1)

theorem dt_vent : dtOver w4 ℂ vent = -1 :=
  (dtOver w4 ℂ).apply_symm_apply _

/-- Analytic covering of E4. -/
def air : ℂ →+ E4.pts ℂ where
  toFun z := E4.expOver ℂ (z • vent)
  map_zero' := by simp
  map_add' := by intros; simp [add_smul]

theorem air_surjective : Function.Surjective air := by
  intro P
  obtain ⟨v,hv⟩ := E4.surjective_expOver_complex P
  refine ⟨-dtOver w4 ℂ v, Eq.trans (congrArg (E4.expOver ℂ) ?_) hv⟩
  apply (dtOver w4 ℂ).injective
  simp only [map_smul, dt_vent, smul_eq_mul, mul_neg, mul_one, neg_neg]

theorem air_t :
    AnalyticAt ℂ (fun z => t (air z)) 0 ∧ HasDerivAt (fun z => t (air z)) (-1) 0 := by
  rw [← dt_vent]
  exact regular_t w4 vent

theorem air_poles :
    Tendsto (fun z => z^2 * x (air z)) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun z => z^3 * y (air z)) (𝓝[≠] 0) (𝓝 1) := by
  have h := principal_exp w4 vent (by rw [dt_vent]; norm_num)
  rw [dt_vent] at h
  norm_num at h
  exact h

private theorem relay (f : E4.pts ℂ → ℂ) (z c : ℂ)
    (a : AnalyticAt ℂ (fun w => f (air z + air w)) 0)
    (d : HasDerivAt (fun w => f (air z + air w)) c 0) :
    AnalyticAt ℂ (fun w => f (air w)) z ∧ HasDerivAt (fun w => f (air w)) c z := by
  rw [show (0:ℂ) = z - z from (sub_self _).symm] at a d
  constructor
  · simpa [Function.comp_def] using
      a.comp (f := fun x => x - z) (analyticAt_id.sub (analyticAt_const (v := z)))
  · simpa [Function.comp_def] using
      d.comp z (h := fun x => x - z) ((hasDerivAt_id z).sub_const z)

theorem air_x {z : ℂ} (hz : air z ≠ 0) :
    AnalyticAt ℂ (fun w => x (air w)) z ∧
      HasDerivAt (fun w => x (air w)) (-(2*y (air z))) z := by
  refine relay _ _ _ (regular_xy w4 vent _ hz).1 ?_
  simpa [dt_vent] using! hasDerivAt_x w4 vent _ hz

theorem air_y {z : ℂ} (hz : air z ≠ 0) :
    AnalyticAt ℂ (fun w => y (air w)) z ∧
      HasDerivAt (fun w => y (air w)) (-(3*x (air z)^2 + 4)) z := by
  refine relay _ _ _ (regular_xy w4 vent _ hz).2 ?_
  simpa [dt_vent] using! hasDerivAt_y w4 vent _ hz

private theorem unit_kernel (v : (E 1).LieOver ℂ) :
    (E 1).expOver ℂ v = 0 ↔
    ∃ a b : ℤ, dtOver (W 1) ℂ v = period * (a + b * I) := by
  exact Source.kernel v

theorem air_kernel (z : ℂ) :
    air z = 0 ↔ ∃ a b : ℤ, z = nu * (a + b * I) := by
  let u := -(1+I)⁻¹
  have hi : (1+I)^2 = 2*I := by linear_combination Complex.I_sq
  have hi' : (1+I)^4 = -4 := by
    rw [show 4 = 2*2 from rfl, pow_mul, hi, mul_pow, Complex.I_sq]
    norm_num
  have hn : 1+I ≠ 0 := by intro h; rw [h] at hi'; norm_num at hi'
  have hu : u^4*4 = -1 := by
    rw [show u = _ from rfl, (by decide : Even 4).neg_pow, inv_pow, hi']
    norm_num
  rw [← (GS.isoPt (beam u hu) (.id ℂ)).map_eq_zero_iff]
  change (beam u hu).hom.app (.id ℂ) (E4.expOver ℂ (z • vent)) = 0 ↔ _
  erw [(beam u hu).hom.app_exp, unit_kernel, dtOver_beam]
  rw [map_smul, dt_vent, smul_eq_mul]
  simp only [u, inv_neg, inv_inv, mul_neg, neg_mul, neg_neg, mul_one]
  simp_rw [nu, div_mul_eq_mul_div, eq_div_iff_mul_eq hn]
  rw [mul_comm _ z]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L
