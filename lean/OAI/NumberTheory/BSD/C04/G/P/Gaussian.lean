module
public import OAI.NumberTheory.HeckeWeil.M.Scan
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian lemmas

Two supplements to the HeckeWeil Gaussian library:
* constructing an abstract Gaussian model on finitely many variables
  with any prescribed positive semidefinite covariance;
* shifting threshold in a high scan event (signed increment).
-/

@[expose] public noncomputable section

open ProbabilityTheory MeasureTheory OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss

namespace OAI.NumberTheory.BSD.C04.G

variable {ι : Type*}

section

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma rv_clm (X : RV ι) : ∃ L : Sample ι →L[ℝ] ℝ, ⇑X = L := by
  induction X using RV.induction with
  | zero => exact ⟨0, rfl⟩
  | coord i => exact ⟨.proj i, rfl⟩
  | add X Y h k =>
    obtain ⟨L,h⟩ := h
    obtain ⟨M,k⟩ := k
    exact ⟨L+M, congrArg₂ (·+·) h k⟩
  | smul r X h =>
    obtain ⟨L,h⟩ := h
    exact ⟨r • L, congrArg (r • ·) h⟩

/-- Construct a Gaussian model with prescribed covariance `A`
(assuming positive semidefinite). -/
def gaussianModel (A : Matrix ι ι ℝ) : Model ι where
  P := (multivariateGaussian 0 A).map (EuclideanSpace.equiv ι ℝ)
  prob := by infer_instance
  normal X := by
    obtain ⟨L,h⟩ := rv_clm X
    rw [h]
    refine ⟨IsGaussian.hasGaussianLaw_id.map L, ?_⟩
    rw [L.integral_comp_id_comm (IsGaussian.hasGaussianLaw_id.integrable)]
    rw [integral_map (by fun_prop) (by fun_prop),
      ContinuousLinearEquiv.integral_comp_id_comm, integral_id_multivariateGaussian,
      map_zero, map_zero]

lemma gaussianModel_cov {A : Matrix ι ι ℝ} (h : A.PosSemidef) (i j : ι) :
    (gaussianModel A).c (coord i) (coord j) = A i j := by
  change cov[_,_; Measure.map _ _] = _
  rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  exact covariance_eval_multivariateGaussian h i j

lemma gaussianModel_scan (A : Matrix ι ι ℝ) (u : ℝ) :
    (gaussianModel A).P.real (scan coord u) =
    (multivariateGaussian 0 A).real {x | ∃ i, u ≤ x i} := by
  rw [measureReal_def, measureReal_def]
  change ((Measure.map _ _) _).toReal = _
  rw [Measure.map_apply (by fun_prop) (meas_scan (by fun_prop))]
  have e : (EuclideanSpace.equiv ι ℝ) ⁻¹' scan coord u = {x | ∃ i, u ≤ x i} := by
    ext x
    rw [Set.mem_preimage, Set.mem_ofPred_eq, scan, Set.mem_iUnion]
    rfl
  rw [e]

end

section
open Real

/-- Signed shift in threshold (`t`, possibly negative) in a scan.
Compare `Model.scan_shift` in the HeckeWeil Gaussian library.
`Z` has constant covariance `v>0` with all scan observables. -/
lemma scan_compare {J : Type*} [Fintype J]
    (S : Model ι) (Y : J → RV ι) (h : ∀ i, S.c (Y i) (Y i) ≤ 1)
    (Z : RV ι) (hz : S.c Z Z ≤ 1) {v : ℝ} (hv : 0 < v) (cv : ∀ i, S.c Z (Y i) = v)
    {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (t : ℝ) :
    S.P.real (scan Y u) ≤
      exp (u * t + ((t/v)^2 / 2 + |t/v| * a)) * S.P.real (scan Y (u+t)) +
      Fintype.card J * exp (-u^2/2) * (2 * exp (-a^2/2)) := by
  let B := {ω | a ≤ |Z ω - u * v|}
  have mb : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  rw [← measureReal_sdiff_add_inter mb]
  refine add_le_add ?_ (Model.scan_conc hu le_rfl h hz cv ha)
  rw [← inv_mul_le_iff₀ (exp_pos _), ← Real.exp_neg]
  apply S.lower ((t/v) • Z) ((meas_scan (by fun_prop)).diff mb)
  · rintro ω ⟨-,hw⟩
    have k : (t/v) * (Z ω - u*v) ≤ |t/v| * a := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (not_le.mp hw).le (abs_nonneg _)
    rw [S.c_smul_left, S.c_smul_right, RV.smul_eval]
    linear_combination k + u * div_mul_cancel₀ t hv.ne' + ((t/v)^2/2) * hz
  · rintro ω ⟨hω,-⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [spike, Set.mem_ofPred_eq, S.eval_shift, S.c_smul_right, S.symm, cv, div_mul_cancel₀ _ hv.ne']
    exact add_le_add hi le_rfl

end

end OAI.NumberTheory.BSD.C04.G
