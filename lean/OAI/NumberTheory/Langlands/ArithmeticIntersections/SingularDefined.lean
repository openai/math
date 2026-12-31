module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualCompat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
import OAI.Analysis.Langlands.FourierBasic

/-!
# The pole coefficient is determined by the prime coefficients

Thus `SpectralData.determined` can even be applied across modes without
knowing the triviality flags match in advance.

Proof: pole functional unbounded on translates of a bump; Fourier
transforms of temperate measures bounded on such.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Filter
open scoped ContDiff Real

variable {S : Set Nat.Primes} {a a' : ℝ} {b b' : Nat.Primes × ℕ+ → ℂ}
  {μ ν μ' ν' : Measure ℝ}

private lemma bounded (h : IsSignedSpectrum S a b μ ν)
    (f : ℝ → ℂ) (fd : ContDiff ℝ ∞ f) (fk : HasCompactSupport f) :
    ∃ C, ∀ x, ‖(2 * (π : ℂ)) * timeKernel S a b (fun y => f (y - x))‖ ≤ C := by
  refine ⟨(∫ t, ‖angFT f t‖ ∂μ) + ∫ t, ‖angFT f t‖ ∂ν, fun x => ?_⟩
  rw [← h.represents (fun y => f (y - x)) (by fun_prop)
     (fk.comp_homeomorph (Homeomorph.subRight x))]
  refine (norm_sub_le ..).trans (add_le_add ((norm_integral_le_integral_norm _).trans ?_)
    ((norm_integral_le_integral_norm _).trans ?_))
  all_goals simp [angFT_comp_sub_right, Complex.norm_exp]

private lemma unbounded (b : ContDiffBump (0 : ℝ)) :
    Tendsto (fun x : ℝ => ‖pole (fun y => b (y - x))‖) atTop atTop := by
  have hi {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun y => g y * b y) volume :=
    (hg.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
  have hp : 0 < ∫ y, Real.exp (y / 2) * b y :=
    integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (Continuous.mul (by fun_prop) b.continuous)
      (hi (by fun_prop)) (fun _ => mul_nonneg (Real.exp_pos _).le b.nonneg)
      (by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)])
  refine tendsto_atTop_mono (fun x => ?_)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).atTop_mul_const hp)
  change Real.exp (x / 2) * _ ≤ ‖pole _‖
  unfold pole
  rw [← integral_add_right_eq_self (E := ℂ) _ x, ← integral_const_mul]
  simp only [add_sub_cancel_right, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  refine le_trans ?_ (le_abs_self _)
  refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun y => ?_
  apply mul_le_mul_of_nonneg_right _ b.nonneg
  rw [← Real.exp_add, add_comm y, add_div]
  exact le_add_of_nonneg_right (Real.exp_pos _).le

public theorem IsSignedSpectrum.pole_unique (h : IsSignedSpectrum S a b μ ν)
    (h' : IsSignedSpectrum S a' b' μ' ν')
    (hc : ∀ m, m.1 ∉ S → b m = b' m) : a = a' := by
  let u : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : ℝ → ℂ := fun y => u y
  have fd : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp u.contDiff
  have fk : HasCompactSupport f := u.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨C, hC⟩ := bounded h f fd fk
  obtain ⟨C', hC'⟩ := bounded h' f fd fk
  let d : ℂ := (2 * π : ℂ) * ((a : ℂ) - (a' : ℂ))
  have swap g : timeKernel S a b g = timeKernel S a b' g := by
    unfold timeKernel
    congr 1
    apply tsum_congr
    intro m
    split
    · rfl
    · rw [hc m (by assumption)]
  have eq g : d * pole g =
      (2 * π : ℂ) * timeKernel S a b g - (2 * π : ℂ) * timeKernel S a' b' g := by
    rw [swap]
    unfold timeKernel d
    ring
  by_contra hn
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast (by positivity : 2 * π ≠ 0))
    (sub_ne_zero.mpr (by exact_mod_cast hn)))
  obtain ⟨x, hx⟩ := (((unbounded u).const_mul_atTop hd).eventually (eventually_gt_atTop (C + C'))).exists
  rw [← norm_mul, eq] at hx
  exact hx.not_ge ((norm_sub_le ..).trans (add_le_add (hC x) (hC' x)))

open ProbabilityTheory
variable {G : Type*} {J : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [Group J] [TopologicalSpace J] [MeasurableSpace J]
  {h : Nat.Primes → Measure G} {k : Kernel ℝ G}
  {h' : Nat.Primes → Measure J} {k' : Kernel ℝ J}

/-- Removes the pole proviso in `determined`. -/
public theorem SpectralData.pole_unique (h₁ : SpectralData S h k)
    (h₂ : SpectralData S h' k') (X : UDual G) (Y : UDual J)
    (hc : ∀ m, m.1 ∉ S → traceCoeff h X m = traceCoeff h' Y m) :
    poleCoeff X = poleCoeff Y :=
  (h₁.pair X).signed.pole_unique (h₂.pair Y).signed hc

end OAI.NumberTheory.Langlands.ArithmeticIntersections
