module

public import OAI.ArithmeticGeometry.Langlands.FF.Witt
public import OAI.ArithmeticGeometry.Langlands.FF.Estimates
public import OAI.ArithmeticGeometry.Langlands.FF.Scalar
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.ArithmeticGeometry.Langlands.FF.FromWitt
import OAI.ArithmeticGeometry.Langlands.FF.Build.Complete
import OAI.ArithmeticGeometry.Langlands.FF.Build.Saturation
import OAI.ArithmeticGeometry.Langlands.FF.Build.Fraction
import OAI.ArithmeticGeometry.Langlands.FF.Build.Fixed
import OAI.ArithmeticGeometry.Langlands.FF.Build.Resolvent
import OAI.ArithmeticGeometry.Langlands.FF.ThetaLog
import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-!
# Annulus ring construction: closure

Canonical FF theory and its laws.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.Canonical

open NumberTheory.Langlands

open Filter Topology

private theorem divisor_block [Theory] [WittData] [Theta] [Estimates] :
    TLaws ∧ Divisors := by
  exact Build.divisors

/-! Final scalar interpolation. -/

section
open B Sen

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedAlgebra (Cp p) C] [Perfectoid p C]
variable [Theta]

local notation "φ" => frob p (Tilt p C)
local notation "r" => res p (Tilt p C) Region.unit.le_allPlus

omit [NormedAlgebra (Cp p) C] in
private lemma degree_one (y : C) :
    ∃ x, φ x = p * x ∧ theta p C (r x) = y := by
  have ht : Tendsto (fun a : ℚ_[p] => ‖a • y‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_id.smul continuous_const).norm.tendsto
      (0 : ℚ_[p]) (f := fun a => ‖a • y‖)).mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha, ha'⟩ := ((ht.eventually (gt_mem_nhds (pExpRadius_pos p))).and
    self_mem_nhdsWithin).exists
  change ‖a • y‖ < pExpRadius p at ha
  change a ≠ 0 at ha'
  obtain ⟨z,hz⟩ := Tilt.surjective_sharp (p := p) (NormedSpace.exp (a • y))
  have h : ‖z - 1‖ < 1 := by
    apply near_one_of_sharp
    rw [hz, norm_exp_sub_one p ha]
    exact ha.trans (pExpRadius_lt_one p)
  refine ⟨a⁻¹ • logTeich p .allPlus z, ?_, ?_⟩
  · rw [map_smul, frob_logTeich h, mul_smul_comm]
  · rw [map_smul, res_logTeich h, map_smul, theta_logTeich h, hz, pLog_exp p ha,
      inv_smul_smul₀ ha']


variable [TLaws] [Divisors]

private lemma interpolation (n : ℕ) (y : Bt p C .unit) :
    ∃ x, φ x = p^n * x ∧ t p C .unit ^ n ∣ y - r x := by
  induction n generalizing y with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,ha'⟩ := degree_one (p := p) (theta p C y)
    obtain ⟨b,hb,hb'⟩ := degree_one (p := p) (1 : C)
    have hd : t p C .unit ∣ y - r (a*b^n) := by
      rw [← associated_xiP_t_unit.dvd_iff_dvd_left,
        Divisors.xiP_dvd_iff (Region.mem_unit.mpr rfl), res_self,
        map_sub, map_mul, map_pow, map_mul, map_pow, ha', hb', one_pow, mul_one, sub_self]
    obtain ⟨z,hz⟩ := hd
    obtain ⟨x,hx,h⟩ := ih z
    refine ⟨a*b^n + t p C .allPlus * x, ?_, ?_⟩
    · rw [map_add, map_mul, map_pow, map_mul, frob_t, ha, hb, hx]
      ring
    · rw [map_add, ← sub_sub, hz, map_mul, res_t, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ h

omit [IsAlgClosed C] in
private lemma kernel [WittData] [Estimates] (n : ℕ) (x : Bt p C .allPlus)
    (h : φ x = p^n * x) (d : t p C .unit ^ n ∣ r x) :
    ∃ c : ℚ_[p], x = c • t p C .allPlus ^ n := by
  obtain ⟨y,rfl⟩ := t_pow_dvd_of_frob x h d
  have hp : (p : Bt p C .allPlus) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Bt p C .allPlus)), map_ne_zero]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [map_mul, map_pow, frob_t, mul_pow, ← mul_assoc _ _ y] at h
  have eq := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hp)
    (pow_ne_zero _ t_ne_zero)) h
  obtain ⟨c,rfl⟩ := Build.fixed y eq
  exact ⟨c, by rw [Algebra.smul_def, mul_comm]⟩

end

private theorem scalar_block [Theory] [WittData] [Theta] [Estimates] [TLaws] [Divisors] :
    ScalarTheory where
  frob_sub_pow_surjective := Build.Resolvent.pow_surjective
  fixed_frob := Build.fixed
  fixed_frob_pow := fun _ => Build.fixed_pow
  exists_degree_one := degree_one
  exists_fraction := Build.fraction
  interpolate := interpolation
  interpolate_ker := kernel

public theorem exists_core : ∃ T : Theory, Nonempty (@WittData T) := by
  exact Build.exists_core

/-- Chosen system of annulus rings. -/
public scoped instance theory : Theory := exists_core.choose

public scoped instance wittData : WittData := exists_core.choose_spec.some

public theorem hasTheta : Nonempty Theta := theta_nonempty

public scoped instance thetaData : Theta := hasTheta.some

public scoped instance estimatesData : Estimates := estimates

public scoped instance tLaws : TLaws := divisor_block.1

public scoped instance divisors : Divisors := divisor_block.2

public scoped instance scalarTheory : ScalarTheory := scalar_block

end OAI.ArithmeticGeometry.Langlands.FF.Canonical
