module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Mixed
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Wave
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Moments of wave profiles
-/

public section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.C09

variable {G : QGroup}

lemma integral_kappa_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ) (g : G → E) :
    ∫ z, f z.t • g z.g ∂kappa G = (∫ x, f x) • ∫ y, g y ∂G.haar :=
  (MeasurePreserving.integral_comp'
    (f := Z.equivProd.toHomeomorph.toMeasurableEquiv)
    kappa_toProd (fun p => f p.1 • g p.2)).trans (integral_prod_smul f g)

lemma integral_kappa_mul (f : ℝ → ℝ) (g : G → ℝ) :
    ∫ z, f z.t * g z.g ∂kappa G = (∫ x, f x) * ∫ y, g y ∂G.haar :=
  integral_kappa_smul f g

lemma haar_integrable {E : Type*} [NormedAddCommGroup E] {f : G → E}
    (hf : Continuous f) : Integrable f G.haar :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma integral_haar_inner {f : G → ℍ} (hf : Continuous f) (q : ℍ) :
    ∫ x, ⟪f x, q⟫ ∂G.haar = ⟪∫ x, f x ∂G.haar, q⟫ := by
  simp_rw [real_inner_comm q _]
  exact (innerSL ℝ q).integral_comp_comm (haar_integrable hf)

namespace Wave

variable (w : Wave) (h : G.Full)
include h

lemma integral_harmonic :
    ∫ x, w.harmonic x ∂G.haar = w.b := by
  unfold harmonic
  rw [integral_add (integrable_const _) (haar_integrable (by fun_prop)),
    integral_const, integral_const_mul, integral_haar_inner (by fun_prop),
    h.integral_coe]
  simp

lemma integral_harmonic_smul :
    ∫ x, w.harmonic x • (x : ℍ) ∂G.haar = w.q := by
  simp only [harmonic, add_smul, mul_smul]
  rw [integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
    integral_smul, h.integral_coe, smul_zero, zero_add,
    integral_smul, h.cov, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

lemma integral_harmonic_mul (v : Wave) :
    ∫ x, w.harmonic x * v.harmonic x ∂G.haar =
      w.b * v.b + 4 * ⟪w.q, v.q⟫ := by
  have h1 (x : G) :
      w.harmonic x * v.harmonic x =
        w.harmonic x * v.b + 4 * ⟪w.harmonic x • (x : ℍ), v.q⟫ := by
    unfold harmonic; rw [real_inner_smul_left]; ring
  simp_rw [h1]
  rw [integral_add (haar_integrable (by fun_prop)) (haar_integrable (by fun_prop)),
    integral_mul_const, integral_harmonic w h, integral_const_mul,
    integral_haar_inner (by fun_prop), integral_harmonic_smul w h]

lemma mass_profile : (w.profile G).mass = w.mass := by
  let f (t : ℝ) := Real.exp (-t/2) / w.L
  have h1 (z : Z G) :
      w.profile G z = w.I.indicator f z.t * w.harmonic z.g := by
    by_cases hz : z.t ∈ w.I
    · rw [profile_of_mem w hz, indicator_of_mem hz, density]
      dsimp [f]; ring
    · rw [profile_of_notMem w hz, indicator_of_notMem hz, zero_mul]
  unfold Profile.mass
  simp_rw [h1]
  rw [integral_kappa_mul, integral_harmonic w h,
    integral_indicator w.measurableSet_I]
  unfold f
  rw [integral_div, I, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le w.left_lt_right.le]
  simp_rw [show ∀ t : ℝ, -t/2 = -(1/2)*t by intros; ring]
  rw [intervalIntegral.integral_comp_mul_left _ (by norm_num), integral_exp,
    smul_eq_mul, mass]
  ring_nf

lemma comass_profile : (w.profile G).comass = w.comass := by
  rw [← Profile.mass_rev, ← profile_star, mass_profile _ h, mass_star]

omit h in
lemma profile_mul_norm_s (z : Z G) :
    w.profile G z * ‖z.s‖ =
      w.I.indicator (fun _ => w.L⁻¹) z.t * w.harmonic z.g := by
  by_cases hz : z.t ∈ w.I
  · rw [profile_of_mem w hz, indicator_of_mem hz, density,
      Z.norm_s, neg_div, Real.exp_neg]
    field_simp
  · rw [profile_of_notMem w hz, indicator_of_notMem hz, zero_mul, zero_mul]

omit h in
lemma integral_interval :
    ∫ t, w.I.indicator (fun _ => w.L⁻¹) t = 1 := by
  rw [integral_indicator w.measurableSet_I, setIntegral_const, smul_eq_mul, I,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr w.left_lt_right.le)]
  exact mul_inv_cancel₀ w.L_pos.ne'

lemma amp_profile : (w.profile G).amp = w.b := by
  simp only [Profile.amp, profile_mul_norm_s]
  rw [integral_kappa_mul, integral_interval, integral_harmonic w h, one_mul]

lemma q_profile : (w.profile G).q = w.q := by
  have h1 (z : Z G) :
      w.profile G z • z.s =
        w.I.indicator (fun _ => w.L⁻¹) z.t • (w.harmonic z.g • (z.g : ℍ)) := by
    rw [Z.s, smul_smul, smul_smul, ← Z.norm_s, profile_mul_norm_s]
  simp only [Profile.q, h1]
  rw [integral_kappa_smul _ (fun g => w.harmonic g • (g : ℍ)),
    integral_interval, integral_harmonic_smul w h, one_smul]

end Wave

namespace Packet

variable (p : Packet) (h : G.Full)
include h

lemma mass_profile : (p.profile G).mass = p.mass := by
  induction p <;> simp [Wave.mass_profile _ h, *]

lemma comass_profile : (p.profile G).comass = p.comass := by
  induction p <;> simp [Wave.comass_profile _ h, *]

lemma q_profile : (p.profile G).q = p.q := by
  induction p <;> simp [Wave.q_profile _ h, *]

lemma amp_profile : (p.profile G).amp = p.b := by
  induction p <;> simp [Wave.amp_profile _ h, *]

end Packet
end OAI.NumberTheory.BSD.RADCOM.C09
