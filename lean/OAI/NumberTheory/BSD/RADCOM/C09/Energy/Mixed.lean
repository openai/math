module

public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# Quaternionic moment of a profile
-/

@[expose] public section

noncomputable section

open scoped Quaternion
open MeasureTheory Filter

namespace OAI.NumberTheory.BSD.RADCOM.Profile

variable {G : QGroup} (P Q : Profile G)

/-- Mixed entry. -/
def q : ℍ := ∫ z, P z • z.s ∂kappa G

/-- Amplitude moment (square-root-rate weighted mass). -/
def amp : ℝ := ∫ z, P z * ‖z.s‖ ∂kappa G

lemma integrable_amp : Integrable (fun z => P z * ‖z.s‖) (kappa G) := by
  simp_rw [mul_comm (P _) _]
  exact (P.weight (fun z => ‖z.s‖) Z.continuous_s.norm (fun _ => norm_nonneg _)).integrable

lemma integrable_q : Integrable (fun z => P z • z.s) (kappa G) :=
  P.integrable_amp.mono' (P.measurable.aestronglyMeasurable.smul
    Z.continuous_s.aestronglyMeasurable) (Eventually.of_forall fun z => by
      rw [norm_smul, Real.norm_of_nonneg (P.nonneg z)])

lemma norm_q_le_amp : ‖P.q‖ ≤ P.amp :=
  norm_integral_le_of_norm_le P.integrable_amp <|
    Eventually.of_forall fun z => by rw [norm_smul, Real.norm_of_nonneg (P.nonneg z)]

lemma amp_nonneg : 0 ≤ P.amp := (norm_nonneg _).trans P.norm_q_le_amp

lemma amp_mono {P Q : Profile G} (h : P ≤ Q) : P.amp ≤ Q.amp :=
  integral_mono P.integrable_amp Q.integrable_amp fun z =>
    mul_le_mul_of_nonneg_right (h z) (norm_nonneg _)

@[simp] lemma q_zero : (0 : Profile G).q = 0 := by simp [q]

@[simp] lemma q_add : (P+Q).q = P.q + Q.q := by
  simp only [q, add_apply, add_smul]
  exact integral_add P.integrable_q Q.integrable_q

lemma q_sub {P Q : Profile G} (h : Q ≤ P) :
    (P-Q).q = P.q - Q.q := by
  rw [eq_sub_iff_add_eq, ← q_add, tsub_add_cancel_of_le h]

lemma q_sum {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).q = ∑ i ∈ s, (f i).q :=
  map_sum (⟨⟨q, q_zero⟩, q_add⟩ : Profile G →+ ℍ) f s

lemma q_scale (a : ℝ) :
    (P.scale a).q = max 0 a • P.q := by
  simp [q, scale_apply, mul_smul, integral_smul]

@[simp] lemma amp_zero : (0 : Profile G).amp = 0 := by simp [amp]

@[simp] lemma amp_add : (P+Q).amp = P.amp + Q.amp := by
  simp only [amp, add_apply, add_mul]
  exact integral_add P.integrable_amp Q.integrable_amp

lemma amp_sub {P Q : Profile G} (h : Q ≤ P) :
    (P-Q).amp = P.amp - Q.amp := by
  rw [eq_sub_iff_add_eq, ← amp_add, tsub_add_cancel_of_le h]

lemma amp_sum {ι : Type*} (s : Finset ι) (f : ι → Profile G) :
    (∑ i ∈ s, f i).amp = ∑ i ∈ s, (f i).amp :=
  map_sum (⟨⟨amp, amp_zero⟩, amp_add⟩ : Profile G →+ ℝ) f s

lemma amp_scale (a : ℝ) :
    (P.scale a).amp = max 0 a * P.amp := by
  simp [amp, scale_apply, mul_assoc, integral_const_mul]

@[simp] lemma q_rt (y : Z G) : (P.rt y).q = P.q * y.s := by
  rw [q, q, ← integral_mul_right_eq_self _ y,
    ← integral_mul_const_of_integrable P.integrable_q]
  simp

@[simp] lemma q_ltv (y : Z G) : (P.ltv y).q = y.s * P.q := by
  rw [q, q, ← integral_mul_left_eq_self _ y,
    ← integral_const_mul_of_integrable P.integrable_q]
  simp

@[simp] lemma amp_rt (y : Z G) : (P.rt y).amp = ‖y.s‖ * P.amp := by
  rw [mul_comm _ P.amp, amp, amp, ← integral_mul_right_eq_self _ y,
    ← integral_mul_const]
  simp [mul_assoc]

@[simp] lemma amp_ltv (y : Z G) : (P.ltv y).amp = ‖y.s‖ * P.amp := by
  rw [amp, amp, ← integral_mul_left_eq_self _ y, ← integral_const_mul]
  simp [mul_left_comm]

lemma rev_smul_s_inv (z : Z G) :
    P.rev z⁻¹ • z⁻¹.s = star (P z • z.s) := by
  rw [rev_inv, Quaternion.star_smul, Z.s_inv, Quaternion.inv_def, Z.normSq_s,
    smul_smul, mul_comm _ z.R⁻¹, inv_mul_cancel_left₀ z.R_ne_zero]

@[simp] lemma q_rev : P.rev.q = star P.q := by
  rw [q, q, ← integral_inv_eq_self]
  simp_rw [rev_smul_s_inv]
  have : StarModule ℝ ℍ := ⟨fun r q => Quaternion.star_smul r q⟩
  exact ContinuousLinearEquiv.integral_comp_comm
    (starL ℝ : ℍ ≃L[ℝ] ℍ) _

@[simp] lemma amp_rev : P.rev.amp = P.amp := by
  rw [amp, amp, ← integral_inv_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simpa only [norm_star, norm_smul, Real.norm_of_nonneg (P.nonneg z),
    Real.norm_of_nonneg (P.rev.nonneg z⁻¹)] using congrArg norm (P.rev_smul_s_inv z)

/-- Estimate for a thin layer whose quaternion varies little. -/
lemma norm_q_sub_smul_le (c : ℍ) {ε : ℝ}
    (h : ∀ z ∈ P.support, dist z.s c ≤ ε) :
    ‖P.q - P.mass • c‖ ≤ P.mass * ε := by
  rw [q, mass, ← integral_smul_const, ← integral_mul_const,
    ← integral_sub P.integrable_q (P.integrable.smul_const c)]
  refine norm_integral_le_of_norm_le (P.integrable.mul_const ε)
    (Eventually.of_forall fun z => ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (P.nonneg z)]
  by_cases hz : z ∈ P.support
  · rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (h z hz) (P.nonneg z)
  · rw [P.eq_zero_of_notMem_support hz, zero_mul, zero_mul]

end OAI.NumberTheory.BSD.RADCOM.Profile
