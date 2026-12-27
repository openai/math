module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Laplace bounds for bumps supported in nonnegative time

Factored with Window.High.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar Real Set MeasureTheory
open scoped Topology ContDiff

structure Hull (width : ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  support : tsupport ψ ⊆ Icc 0 width

variable {width : ℝ} {ψ : ℝ → ℂ}

lemma Hull.compact (h : Hull width ψ) : HasCompactSupport ψ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h.support

lemma Hull.diff (h : Hull width ψ) : Hull width (deriv ψ) :=
  ⟨(contDiff_infty_iff_deriv.mp h.smooth).2, tsupport_deriv_subset.trans h.support⟩

lemma Hull.ibp (h : Hull width ψ) (z : ℂ) : lap (deriv ψ) z = -(z * lap ψ z) := by
  have d : P1.HasDecay (|z.re|+1) (fun _ : Unit => ψ) :=
    .of_compact (finite_range _) (fun _ => h.smooth) (fun _ => h.compact)
  exact d.laplace_deriv (by simp : |z.re| < _) ()

lemma Hull.block (h : Hull width ψ) :
    ∃ C : ℝ, ∀ z : ℂ, z.re ≤ 1 → ‖lap ψ z‖ ≤ C := by
  refine ⟨∫ t, exp width * ‖ψ t‖, fun z hz => norm_integral_le_of_norm_le
    ((h.smooth.continuous.integrable_of_hasCompactSupport h.compact).norm.const_mul _)
    (.of_forall fun t => ?_)⟩
  by_cases hn : ψ t = 0
  · simp [hn]
  have ht := h.support (subset_tsupport _ hn)
  rw [norm_mul, Complex.norm_exp]
  gcongr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (mul_le_of_le_one_left ht.1 hz).trans ht.2

lemma Hull.decay (h : Hull width ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ≤ 0 →
    ‖lap ψ z‖ ≤ C * (1+z.im^2)⁻¹ := by
  obtain ⟨A,f⟩ := h.block
  obtain ⟨B,g⟩ := h.diff.diff.block
  refine ⟨|A|+|B|, by positivity, fun z hz => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one]
  have h1 := hz.trans zero_le_one
  refine add_le_add ((f z h1).trans (le_abs_self A)) ?_
  refine le_trans ?_ ((g z h1).trans (le_abs_self B))
  rw [h.diff.ibp, h.ibp, norm_neg, norm_mul, norm_neg, norm_mul, ← mul_assoc,
    ← sq, mul_comm _ ‖lap ψ z‖, ← sq_abs z.im]
  gcongr
  exact Complex.abs_im_le_norm _

namespace Cut

def spike (f : ℝ → ℝ) (z : ℂ) (u : ℝ) : ℂ := Complex.exp (z*u) * f u

structure Majorant (a C : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg (u : ℝ) : 0 ≤ f u
  one (u : ℝ) : u ∈ Ioc a (a+1) → f u = 1
  int (z : ℂ) : Integrable (spike f z)
  decay (z : ℂ) : z.re ≤ 0 → ‖∫ u, spike f z u‖ ≤ C * (1+z.im^2)⁻¹

lemma majorant {a : ℝ} (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∃ f, Majorant a C f := by
  let f : ContDiffBump (a+1/2) := ⟨1/2, a+1/2, by norm_num, by linarith⟩
  have h : Hull (2*a+1) (fun x => (f x : ℂ)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp f.contDiff, ?_⟩
    have sub : tsupport (fun x => (f x : ℂ)) ⊆ tsupport f :=
      closure_mono (fun x hx e => hx (by simp [e]))
    refine sub.trans ?_
    rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by dsimp [f]; linarith) (by dsimp [f]; linarith)
  obtain ⟨C,hC,d⟩ := h.decay
  refine ⟨C,hC,f, fun _ => f.nonneg, ?_, ?_, d⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [Real.closedBall_eq_Icc]
    constructor <;> dsimp [f] <;> linarith [hx.1, hx.2]
  · intro z
    exact ((show Continuous (fun x : ℝ => Complex.exp (z*x)) from by fun_prop).mul
      h.smooth.continuous).integrable_of_hasCompactSupport h.compact.mul_left

end Cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
