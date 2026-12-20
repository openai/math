module
public import OAI.NumberTheory.HeckeWeil.E1.Zeros
public import OAI.NumberTheory.HeckeWeil.E1.LogBound
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Difference form of Hadamard's formula, for roots in a strip
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.E1

open Complex Metric

/-- Little-oh of quadratic exponential, global form. -/
def SmallGrowth (f : ℂ → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (C + ε * ‖z‖ ^ 2)

variable {f : ℂ → ℂ}

lemma SmallGrowth.disk (h : SmallGrowth f) {a} (ha : f a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ z ∈ sphere a (8 * R), ‖f z‖ ≤ ‖f a‖ * Real.exp (δ * R ^ 2) := by
  obtain ⟨C, hC⟩ := h (δ / 162) (by positivity)
  have ha' : 0 < ‖f a‖ := norm_pos_iff.mpr ha
  filter_upwards [eventually_ge_atTop ‖a‖, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * (C - Real.log ‖f a‖) / δ)] with R hr h1 hc z hz
  rw [mem_sphere] at hz
  have hu : ‖z‖ ≤ 9 * R := by
    have := dist_triangle z a 0; rw [hz, dist_zero_right, dist_zero_right] at this; linarith
  apply (hC z).trans
  rw [← Real.exp_log ha', ← Real.exp_add, Real.exp_le_exp]
  have : ‖z‖ ^ 2 ≤ (9 * R) ^ 2 := by gcongr
  rw [div_le_iff₀ hδ] at hc
  nlinarith [show δ * R ≤ δ * R ^ 2 by gcongr; nlinarith]

namespace Entire

/-- Formula for a difference of log derivatives by contributions from the roots,
with disk cutoff going to infinity. -/
lemma approx (hf : Entire f) (hs : SmallGrowth f) {a b : ℂ} (ha : f a ≠ 0) (hb : f b ≠ 0) :
    Tendsto (fun R : ℝ =>
      ∑ r ∈ hf.disk a (4 * R), ((a - r.val)⁻¹ - (b - r.val)⁻¹))
    atTop (𝓝 (logDeriv f a - logDeriv f b)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (8 * (dist b a + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hs.disk ha hδ, eventually_gt_atTop (dist b a)] with R hh hz
  have hR : 0 < R := dist_nonneg.trans_lt hz
  obtain ⟨g, hg, eq, hn⟩ := hf.factor_disk a (4 * R)
  let s := hf.disk a (4 * R)
  let P := fun z => ∏ r ∈ s, (z - r.val)
  change ∀ z, f z = P z * g z at eq
  have hp : 0 < ‖P a‖ := by
    rw [eq] at ha
    exact norm_pos_iff.mpr (left_ne_zero_of_mul ha)
  -- Pass relative growth bound to g: on radius 8R each removed factor is larger
  -- (or as large) in modulus as at a. Then use maximum principle.
  have hg' (w) (hw : w ∈ ball a (4 * R)) : ‖g w‖ ≤ ‖g a‖ * Real.exp (δ * R ^ 2) := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball a (8 * R)) isBounded_ball
      hg.diff.diffContOnCl ?_ (subset_closure (ball_subset_ball (by linarith) hw))
    intro z hz
    rw [frontier_ball _ (by positivity)] at hz
    rw [← mul_le_mul_iff_right₀ hp]
    specialize hh z hz
    rw [eq, eq, norm_mul, norm_mul, mul_assoc] at hh
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hh
    simp only [P, norm_prod, ← dist_eq_norm]
    refine Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) (fun r hr => ?_)
    rw [dist_comm a]
    linarith only [hf.mem_disk.mp hr, mem_sphere.mp hz, dist_triangle z r.val a]
  -- So the g contribution to the difference of log derivatives is negligible.
  have key := logDeriv_dist hR (by positivity) hg.diff.differentiableOn hn hg' hz
  have hd (z) (hz : f z ≠ 0) :
      logDeriv f z = (∑ r ∈ s, (z - r.val)⁻¹) + logDeriv g z := by
    rw [eq] at hz
    calc
      _ = logDeriv P z + logDeriv g z :=
        (congrArg (fun h => logDeriv h z) (funext eq)).trans
          (logDeriv_mul z (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)
            (by unfold P; fun_prop) (hg.diff z))
      _ = _ := by
        unfold P
        rw [logDeriv_fun_prod (f := fun (r : Root f) z => z - r.val)
          (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz)) (by intros; fun_prop)]
        simp [logDeriv_apply]
  rw [hd a ha, hd b hb, Finset.sum_sub_distrib, dist_eq_norm]
  rw [dist_eq_norm] at key
  apply lt_of_le_of_lt (le_trans _ key)
  · unfold δ; field_simp; nlinarith
  · apply le_of_eq; congr 1; abel

end Entire

open scoped ComplexConjugate

/-- Reflection about Re = 1/2. -/
def reflect (s : ℂ) := 1 - conj s
@[simp] lemma reflect_re (s) : (reflect s).re = 1 - s.re := by simp [reflect]
@[simp] lemma reflect_im (s) : (reflect s).im = s.im := by simp [reflect]

/-- Difference kernel for `s` and its reflection. -/
def splitKernel (s ρ : ℂ) : ℂ :=
  (s - ρ)⁻¹ - (reflect s - ρ)⁻¹

namespace splitKernel
variable {s ρ : ℂ}

lemma le_re (hs : 1 < s.re) (hρ : 0 ≤ ρ.re) :
    ((s - ρ)⁻¹).re ≤ (splitKernel s ρ).re := by
  rw [splitKernel, sub_re, le_sub_self_iff, inv_re]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
  simp; linarith

lemma nonneg (hs : 1 < s.re) (hρ : ρ.re ∈ Icc (0 : ℝ) 1) :
    0 ≤ (splitKernel s ρ).re := by
  apply le_trans _ (le_re hs hρ.1)
  rw [inv_re, sub_re]
  exact div_nonneg (by linarith [hρ.2]) (normSq_nonneg _)

end splitKernel

/-- Real-part formula when all roots are in a strip: use `approx` and nonnegativity
to get a genuine sum. -/
lemma Entire.hadamard (hf : Entire f) (h : SmallGrowth f)
    (strip : ∀ ρ, f ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun r : Root f => (splitKernel s r.val).re)
      (logDeriv f s - logDeriv f (reflect s)).re := by
  let k (r : Root f) := splitKernel s r.val
  let v := logDeriv f s - logDeriv f (reflect s)
  let d (R : ℝ) := hf.disk s (4 * R)
  have ha : f s ≠ 0 := fun e => hs.not_ge (strip s e).2
  have hb : f (reflect s) ≠ 0 := by
    intro e
    have hr := (strip _ e).1
    rw [reflect_re] at hr; linarith
  have hc : Tendsto d atTop atTop :=
    (hf.tendsto_disk _).comp (tendsto_id.const_mul_atTop (by norm_num))
  have ht : Tendsto (fun R => ∑ r ∈ d R, k r) atTop (𝓝 v) := hf.approx h ha hb
  have hn (r) : 0 ≤ (k r).re := splitKernel.nonneg hs (strip _ r.zero)
  have hm : Monotone (fun t => ∑ r ∈ t, (k r).re) := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hn _)
  apply (tendsto_iff_tendsto_subseq_of_monotone hm hc).mpr
  simpa only [Function.comp_def, re_sum] using continuous_re.continuousAt.tendsto.comp ht

end OAI.NumberTheory.HeckeWeil.E1
