module

public import OAI.NumberTheory.Langlands.ArchGL.Discrete.Boundary
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Smooth along the upper root implies finite weight
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open MeasureTheory Filter Topology Complex
open scoped ContDiff

private lemma deriv_ae {f : ℝ → H} {g g' : ℝ → ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t)
    (hg : ∀ x, HasDerivAt (fun s => g s x) (g' t x) t)
    (h : ∀ s, f s =ᵐ[volume] g s) :
    (deriv f t : H) =ᵐ[volume] g' t := by
  have hs (s) : (slope f t s : H) =ᵐ[volume] (fun x => slope (fun r => g r x) t s) := by
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_smul (s-t)⁻¹ (f s - f t), Lp.coeFn_sub (f s) (f t), h s, h t]
      with x ha hb hc hd
    rw [ha, Pi.smul_apply, hb, Pi.sub_apply, hc, hd, slope_def_module]
  obtain ⟨u,hu,hx⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)).exists_seq_tendsto_ae'
  filter_upwards [hx, ae_all_iff.mpr (fun n => hs (u n))] with x h1 h2
  exact tendsto_nhds_unique (h1.congr h2) ((hasDerivAt_iff_tendsto_slope.mp (hg x)).comp hu)

private lemma moment_mem (v : H) (hv : ContDiff ℝ ∞ fun t => mir 1 t v) (m : ℕ) :
    MemLp (fun x => |x|^m * ‖v x‖) 2 volume := by
  let f := fun t => mir 1 t v
  let g := fun (m : ℕ) (t x : ℝ) => exp (I * t * x) * (I * x)^m * v x
  have he (k : ℕ) (t : ℝ) : (iteratedDeriv k f t : H) =ᵐ[volume] g k t := by
    induction k generalizing t with
    | zero =>
      rw [iteratedDeriv_zero]
      filter_upwards [coe_mir 1 t v] with x hx
      simpa [f, factor, g] using hx
    | succ k ih =>
      rw [iteratedDeriv_succ]
      refine deriv_ae (hv.differentiable_iteratedDeriv k
        (by exact_mod_cast (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))) t) ?_ ih
      intro x
      have hd := ((((hasDerivAt_id' t).ofReal_comp.const_mul I).mul_const (x : ℂ)).cexp.mul_const
        ((I*x)^k)).mul_const (v x)
      convert! hd using 1
      unfold g
      push_cast
      ring
  refine (Lp.memLp (iteratedDeriv m f 0)).norm.ae_eq ?_
  filter_upwards [he m 0] with x hx
  simp [hx, g]

private lemma amgm (x : ℝ) {t : ℝ} (ht : 0 < t) : x ≤ t⁻¹ + t * x^2 := by
  rw [← sub_le_iff_le_add, ← one_div, le_div_iff₀ ht]
  nlinarith [sq_nonneg (t*x - 1/2)]

lemma finiteWeight (k : ℕ) (v : H) (hv : ContDiff ℝ ∞ fun t => mir 1 t v) : FiniteWeight k v := by
  have h (m : ℕ) : Integrable (fun x => |x|^m * ‖v x‖ * ‖v x‖) volume :=
    (moment_mem v hv m).integrable_mul (Lp.memLp v).norm
  have hw : Measurable (weight k) := by unfold weight; fun_prop
  refine (integrable_inv_one_add_sq.add ((h k).add (h (k+2)))).mono'
    (hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
  have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with x hx
  have he : ‖weight k x‖^2 = |x|^k := by
    rw [weight, norm_mul, norm_pow, norm_pow, norm_real, norm_real, Real.norm_eq_abs,
      abs_div, abs_abs, div_self (abs_ne_zero.mpr hx), one_pow, one_mul,
      Real.norm_of_nonneg (by positivity), pow_right_comm, Real.sq_sqrt (abs_nonneg _)]
  simp only [Pi.add_apply, norm_mul]
  refine (amgm _ (show 0 < 1 + x^2 by positivity)).trans (le_of_eq ?_)
  rw [mul_pow, he, pow_add, sq_abs]
  ring

end OAI.NumberTheory.Langlands.ArchGL.Discrete
