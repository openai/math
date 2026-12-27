module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Window
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous

/-!
# Smooth truncation for the time-zero explicit formula
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set BSD.P1
open scoped Topology ContDiff
open BSD.Sonar.Line hiding re one_le

structure Fine (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  int (k) : Integrable (iteratedDeriv k φ)

structure Short (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ

def clip (φ : ℝ → ℂ) (T : ℝ) (x : ℝ) := cutoff T x • φ x

variable {φ : ℝ → ℂ}

namespace Short

theorem decay (h : Short φ) : HasDecay 2 (fun _ : Unit => φ) :=
  .of_compact (finite_range _) (fun _ => h.smooth) (fun _ => h.compact)

theorem strip (h : Short φ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ 1 →
    ‖laplace φ z‖ ≤ C / (1+|z.im|)^k := by
  refine ⟨_, ?_, fun z hz => (le_div_iff₀' (by positivity)).mpr (le_trans ?_
    (h.decay.laplace_rapid (by norm_num) hz k ()))⟩
  · exact mul_nonneg (by positivity) (decayNorm_nonneg ..)
  · gcongr
    · norm_num
    · exact abs_im_le_norm _

theorem test (h : Short φ) : Test φ := by
  obtain ⟨C,-,hc⟩ := h.strip 6
  exact ⟨h.smooth.continuous,h.compact,C,fun y => by simpa [Z] using hc (Z y) (by simp [Z])⟩

theorem flip (h : Short φ) : Short (fun t => φ (-t)) :=
  ⟨h.smooth.comp (by fun_prop), h.compact.comp_homeomorph (Homeomorph.neg ℝ)⟩

end Short

theorem clip_le (φ) (T x) : ‖clip φ T x‖ ≤ ‖φ x‖ := by
  rw [clip,norm_smul,Real.norm_of_nonneg (cutoff.nonneg ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff.le_one ..)

theorem clip_limit (φ) (x) : Tendsto (fun T => clip φ T x) atTop (𝓝 (φ x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop |x|] with T h
  rw [clip, cutoff.one h, one_smul]

namespace Fine

theorem short (h : Fine φ) (T : ℝ) : Short (clip φ T) where
  smooth := ((cutoff.decay T).smooth ()).smul h.smooth
  compact := by
    refine .of_support_subset_isCompact (isCompact_Icc (a := -(T+1)) (b := T+1)) (fun x hx => ?_)
    exact abs_le.mp (cutoff.support (by intro he; exact hx (by simp [clip, he]))).le

theorem limit (h : Fine φ) (v : ℝ) :
    Tendsto (fun T => laplace (clip φ T) (I*v)) atTop (𝓝 (laplace φ (I*v))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖)
    (.of_forall fun T => ((h.short T).test.laplace _).aestronglyMeasurable)
    (.of_forall fun T => .of_forall fun x => by simpa [norm_exp] using clip_le φ T x)
    (by simpa using (h.int 0).norm) (.of_forall fun x => (clip_limit φ x).const_mul _)

private theorem decay_iter {a} (hd : HasDecay a (fun _ : Unit => φ)) (k : ℕ) :
    HasDecay a (fun _ : Unit => iteratedDeriv k φ) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

theorem of_decay {a} (hd : HasDecay a (fun _ : Unit => φ)) (ha : 0 < a) : Fine φ :=
  ⟨hd.smooth (), fun k => by simpa using ((decay_iter hd k).laplaceAt (z := 0) (by simpa) ()).integrable⟩

private theorem bound (h : Fine φ) (k n : ℕ) :
    ∃ C, ∀ T (v : ℝ), (1+|v|)^k * ‖laplace (iteratedDeriv n (clip φ T)) (I*v)‖ ≤ C := by
  induction k generalizing n with
  | zero =>
    let f x := 2^n * plateauCost n 1 1 * ∑ i ∈ Finset.range (n+1), ‖iteratedDeriv i φ x‖
    have hi : Integrable f := (integrable_finsetSum _ fun i _ => (h.int i).norm).const_mul _
    refine ⟨∫ x, f x, fun T v => ?_⟩
    rw [pow_zero, one_mul]
    refine norm_integral_le_of_norm_le hi (.of_forall fun x => ?_)
    rw [norm_mul, norm_exp, show (I*v*x).re = 0 by simp, Real.exp_zero, one_mul]
    refine iteratedDeriv_smul_le ((cutoff.decay T).smooth ()) h.smooth ?_ ?_ le_rfl
    · intro i hi'
      refine le_trans ?_ (cutoff.norm_le (J := Unit) T n)
      simpa using (cutoff.decay T).le_norm hi' () x
    · exact fun i hi' => Finset.single_le_sum (fun j _ => norm_nonneg (iteratedDeriv j φ x))
        (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi'))
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih n
    obtain ⟨D,hD⟩ := ih (n+1)
    refine ⟨C+D, fun T v => ?_⟩
    specialize hD T v
    rw [iteratedDeriv_succ, (decay_iter (h.short T).decay n).laplace_deriv (by norm_num) (),
      norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at hD
    rw [pow_succ, mul_assoc, add_mul, one_mul, mul_add]
    exact add_le_add (hC T v) hD

theorem rapid (h : Fine φ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T (v : ℝ),
    ‖laplace (clip φ T) (I*v)‖ ≤ C / (1+|v|)^k := by
  obtain ⟨C,hC⟩ := h.bound k 0
  simp only [iteratedDeriv_zero] at hC
  exact ⟨C, le_trans (by positivity) (hC 0 0), fun T v => (le_div_iff₀' (by positivity)).mpr (hC T v)⟩

end Fine
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
