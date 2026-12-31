module

public import OAI.NumberTheory.Langlands.EulerData.ZetaReg.Binomial
public import OAI.NumberTheory.Langlands.Canonical
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic summation of binomial remainders

`SeriesAt` packages local normal convergence and holomorphy of terms.
We apply it in `SequenceHyp` to summing remainders for a sequence of exponent
of convergence at most one. In particular, differentiating the series at
zero gives (after exponentiation) a canonical product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData.ZetaReg

open Set Filter Complex Metric Canonical
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Terms are holomorphic and admit a summable bound on a neighborhood. -/
def SeriesAt (F : ι → E → ℂ) (x : E) : Prop :=
  ∃ b : ι → ℝ, Summable b ∧
    ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℂ (F i) y ∧ ‖F i y‖ ≤ b i

section

variable {F : ι → E → ℂ} {x : E}

lemma seriesAt (hd : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℂ (F i) y)
    {U : Set E} (hU : U ∈ 𝓝 x)
    {b : ι → ℝ} (hb : Summable b)
    (h : ∀ᶠ i in cofinite, ∀ y ∈ U, ‖F i y‖ ≤ b i) :
    SeriesAt F x := by
  classical
  let S := {i | ∀ y ∈ U, ‖F i y‖ ≤ b i}
  have hf : Sᶜ.Finite := h
  have ha : ∀ᶠ y in 𝓝 x, ∀ i ∈ Sᶜ, ‖F i y‖ ≤ ‖F i x‖ + 1 :=
    hf.eventually_all.mpr (fun i _ ↦
      (hd.self_of_nhds i).continuousAt.norm.eventually (ge_mem_nhds (by linarith)))
  refine ⟨fun i ↦ if i ∈ S then b i else ‖F i x‖ + 1, hb.congr_cofinite ?_, ?_⟩
  · exact h.mono (fun i hi ↦ (ite_eq_left (show i ∈ S from hi)).symm)
  · filter_upwards [hd, hU, ha] with y hy hu ha' i
    refine ⟨hy i, ?_⟩
    split
    · exact ‹i ∈ S› y hu
    · exact ha' i ‹i ∉ S›

namespace SeriesAt

lemma hasSum (h : SeriesAt F x) : HasSum (fun i ↦ F i x) (∑' i, F i x) :=
  (h.choose_spec.1.of_norm_bounded (fun i ↦ (h.choose_spec.2.self_of_nhds i).2)).hasSum

lemma fderiv_sum (h : SeriesAt F x) :
    DifferentiableAt ℂ (fun y ↦ ∑' i, F i y) x ∧
    HasSum (fun i ↦ fderiv ℂ (F i) x) (fderiv ℂ (fun y ↦ ∑' i, F i y) x) := by
  have hs := h.hasSum.summable
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  have hx := mem_ball_self (x := x) (half_pos hr)
  have hs' := (hb.add hb).div_const (r/2)
  have hd (i : ι) (y : E) (hy : y ∈ ball x (r/2)) :
      ‖fderiv ℂ (F i) y‖ ≤ (b i + b i) / (r/2) := by
    have sub : ball y (r/2) ⊆ ball x r :=
      ball_subset_ball' (by linarith [mem_ball.mp hy])
    apply norm_fderiv_le_div_of_mapsTo_ball
      (fun z hz ↦ (h (sub hz) i).1.differentiableWithinAt) _ (half_pos hr)
    intro z hz
    exact (dist_le_norm_add_norm ..).trans (add_le_add (h (sub hz) i).2
      (h (sub (mem_ball_self (half_pos hr))) i).2)
  have d := hasFDerivAt_tsum_of_isPreconnected hs' isOpen_ball (convex_ball x _).isPreconnected
    (fun i y hy ↦ (h (ball_subset_ball (half_le_self hr.le) hy) i).1.hasFDerivAt)
    hd hx hs hx
  rw [d.fderiv]
  exact ⟨d.differentiableAt, (hs'.of_norm_bounded (fun i ↦ hd i x hx)).hasSum⟩

variable {G : ι → ℂ → ℂ} {z : ℂ}

lemma analytic (h : SeriesAt G z) : AnalyticAt ℂ (fun u ↦ ∑' i, G i u) z := by
  obtain ⟨b,hb,he⟩ := h
  exact DifferentiableOn.analyticAt
    (fun u hu ↦ (fderiv_sum (show SeriesAt G u from ⟨b,hb,hu⟩)).1.differentiableWithinAt)
    he.eventually_nhds

lemma deriv (h : SeriesAt G z) : HasSum (fun i ↦ deriv (G i) z) (deriv (fun u ↦ ∑' i, G i u) z) :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).hasSum h.fderiv_sum.2

end SeriesAt

private lemma diff_rem_at (k : ℕ) {z : ℂ} {u a : E → ℂ} (hz : z ≠ 0)
    (hu : DifferentiableAt ℂ u x) (ha : DifferentiableAt ℂ a x)
    (hne : z + a x ≠ 0) (hl : DifferentiableAt ℂ (fun t ↦ log (z + a t)) x) :
    DifferentiableAt ℂ (fun t ↦ rem k z (a t) (u t)) x := by
  unfold rem
  apply DifferentiableAt.sub
  · refine ((hl.mul hu.neg).cexp).congr_of_eventuallyEq ?_
    filter_upwards [(ha.continuousAt.const_add z).eventually_ne hne] with t ht
    rw [cpow_def_of_ne_zero ht]
    rfl
  · apply DifferentiableAt.fun_sum
    intro j _
    simp_rw [cpow_def_of_ne_zero hz]
    have hd := (diff_choose j _).comp x hu.neg
    exact (hd.mul (ha.pow _)).mul (by fun_prop)

end

def CountOne (m : ι → ℕ) (x : ι → ℂ) : Prop :=
  ∀ ⦃magnitude : ℝ⦄, 1 < magnitude → Count m x magnitude

/-- Nonzero sequence in the closed right half-plane. Only indices of nonzero
multiplicity matter. -/
structure SequenceHyp (m : ι → ℕ) (x : ι → ℂ) : Prop where
  count : CountOne m x
  ne (i : ι) : m i ≠ 0 → x i ≠ 0
  re (i : ι) : m i ≠ 0 → 0 ≤ (x i).re

variable {m : ι → ℕ} {x a : ι → ℂ}

lemma CountOne.eventually (h : CountOne m x) (R : ℝ) :
    ∀ᶠ i in cofinite, m i ≠ 0 → R < ‖x i‖ :=
  (h (by norm_num : (1 : ℝ) < 2)).eventually R

lemma CountOne.mono (h : CountOne m x) {n : ι → ℕ} (hn : ∀ i, n i ≤ m i) :
    CountOne n x :=
  fun _ hs ↦ (h hs).mono hn

lemma CountOne.of_le (h : CountOne m x) {y : ι → ℂ} {A B : ℝ}
    (hle : ∀ i, m i ≠ 0 → ‖x i‖ ≤ A + B * ‖y i‖) : CountOne m y := by
  intro s hs
  refine (h hs).summable_of_le (by linarith) (K := 1 + |A| + |B|) (by positivity)
    (Eventually.of_forall (fun i hi ↦ ?_))
  calc
    1 + ‖x i‖ ≤ 1 + (A + B * ‖y i‖) := by gcongr; exact hle i hi
    _ = 1 + A + B * ‖y i‖ := by ring
    _ ≤ _ := by
      nlinarith [le_abs_self A, le_abs_self B, abs_nonneg A, abs_nonneg B, norm_nonneg (y i)]

private lemma SequenceHyp.series_rem_family (h : SequenceHyp m x)
    {u : E → ℂ} {a : ι → E → ℂ} {w : ι → ℂ} {t : E} {A : ℝ} {k : ℕ}
    (hu : 1 < (u t).re + k)
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (hd : ∀ᶠ y in 𝓝 t, DifferentiableAt ℂ u y ∧ ∀ i, m i ≠ 0 →
      DifferentiableAt ℂ (a i) y ∧ x i + a i y ≠ 0 ∧
      DifferentiableAt ℂ (fun z ↦ log (x i + a i z)) y ∧ ‖a i y‖ ≤ A) :
    SeriesAt (fun i z ↦ m i * w i * rem k (x i) (a i z) (u z)) t := by
  obtain ⟨s, hs, hs'⟩ := exists_between hu
  let B := ‖u t‖ + 1
  have hB : 1 ≤ B := by simp [B]
  have hU := hd.and (hd.self_of_nhds.1.continuousAt.eventually
    (((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_re.add continuous_const))).eventually_mem
      (show ‖u t‖ < B ∧ s < (u t).re + k from ⟨by simp [B], hs'⟩)))
  let C := Real.exp (Real.pi * B) * 2 * (B*A)^k
  refine seriesAt ?_ hU (((h.count hs).summable_norm (by linarith)).mul_left C) ?_
  · filter_upwards [hd] with y hy i
    by_cases hm : m i = 0
    · simp [hm]
    obtain ⟨ha,hne,hl,-⟩ := hy.2 i hm
    exact (diff_rem_at k (h.ne i hm) hy.1 ha hne hl).const_mul _
  · filter_upwards [h.count.eventually 1, h.count.eventually (2*B*A)] with i hi hi' z hz
    by_cases hm : m i = 0
    · simp [hm]
    have hA : 0 ≤ A := (norm_nonneg _).trans (hz.1.2 i hm).2.2.2
    rw [norm_mul, norm_mul, norm_natCast, mul_left_comm C]
    refine mul_le_mul (mul_le_of_le_one_right (by positivity) (hw i)) ?_ (norm_nonneg _) (by positivity)
    apply (norm_rem hB (le_of_lt hz.2.1) (h.re i hm) (hz.1.2 i hm).2.2.2 (hi' hm) k).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hi hm).le (neg_le_neg (le_of_lt hz.2.2))) (by positivity)

lemma SequenceHyp.weighted_rem (h : SequenceHyp m x) {w : ι → ℂ}
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (hne : ∀ i, m i ≠ 0 → x i + a i ≠ 0)
    {A : ℝ} (ha : ∀ i, m i ≠ 0 → ‖a i‖ ≤ A)
    {k : ℕ} {u : ℂ} (hu : 1 < u.re + k) :
    SeriesAt (fun i z ↦ m i * w i * rem k (x i) (a i) z) u := by
  exact h.series_rem_family (u := id) (a := fun i _ ↦ a i) hu hw (A := A)
    (Eventually.of_forall fun _ ↦ ⟨differentiableAt_id, fun i hm ↦
      ⟨differentiableAt_const _, hne i hm, differentiableAt_const _, ha i hm⟩⟩)

lemma SequenceHyp.series_rem (h : SequenceHyp m x)
    (hne : ∀ i, m i ≠ 0 → x i + a i ≠ 0)
    {A : ℝ} (ha : ∀ i, m i ≠ 0 → ‖a i‖ ≤ A)
    {k : ℕ} {u : ℂ} (hu : 1 < u.re + k) :
    SeriesAt (fun i z ↦ m i * rem k (x i) (a i) z) u := by
  simpa only [mul_one] using h.weighted_rem (w := fun _ ↦ 1) (by simp) hne ha hu

lemma SequenceHyp.series (h : SequenceHyp m x) {u : ℂ} (hu : 1 < u.re) :
    SeriesAt (fun i z ↦ m i * x i ^ (-z)) u := by
  simpa [rem] using h.series_rem (a := fun _ ↦ 0)
    (by simpa using h.ne) (A := 0) (by simp) (k := 0) (u := u) (by simpa using hu)

def remSum (m : ι → ℕ) (x : ι → ℂ) (w : ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  ∑' i, m i * rem k (x i) w u

lemma SequenceHyp.exp_deriv_remSum (h : SequenceHyp m x)
    {w : ℂ} (hne : ∀ i, m i ≠ 0 → x i + w ≠ 0) :
    exp (-deriv (remSum m x w 2) 0) = canon m x (-w) := by
  have hd := (h.series_rem (a := fun _ ↦ w) hne (fun _ _ ↦ le_rfl)
    (u := 0) (k := 2) (by norm_num)).deriv.neg.cexp
  apply HasProd.unique _ ((h.count (by norm_num)).hasProd _)
  refine hd.congr_fun (fun i ↦ ?_)
  change factor (x i) (-w) ^ m i = exp (-deriv _ _)
  rw [deriv_const_mul_field, ← mul_neg, exp_nat_mul]
  by_cases hm : m i = 0
  · simp [hm]
  rw [deriv_rem_two (h.ne i hm) (hne i hm), neg_add, neg_add, neg_neg,
    exp_add, exp_add, exp_neg (log _), exp_log (hne i hm), exp_log (h.ne i hm),
    factor, ite_eq_right (h.ne i hm), neg_div, sub_neg_eq_add,
    add_mul (x i), mul_inv_cancel₀ (h.ne i hm), div_eq_mul_inv]

/-- Variable-parameter setup for a constant-across-indices shift `w`. -/
structure ShiftFamily (m : ι → ℕ) (x : ι → ℂ) (u w : E → ℂ) (t : E) : Prop where
  diff_u : DifferentiableAt ℂ u t
  diff_w : DifferentiableAt ℂ w t
  ne (i : ι) : m i ≠ 0 → x i + w t ≠ 0
  branch (i : ι) : m i ≠ 0 → DifferentiableAt ℂ (fun y ↦ log (x i + w y)) t

lemma SequenceHyp.rem_shift (h : SequenceHyp m x) {k : ℕ} {t : E} {u w : E → ℂ}
    (hd : ∀ᶠ y in 𝓝 t, ShiftFamily m x u w y)
    (hu : 1 < (u t).re + k) :
    SeriesAt (fun i z ↦ m i * rem k (x i) (w z) (u z)) t := by
  have hb := hd.self_of_nhds.diff_w.continuousAt.norm.eventually
    (ge_mem_nhds (show ‖w t‖ < ‖w t‖ + 1 by linarith))
  simpa only [mul_one] using
    h.series_rem_family hu (a := fun _ ↦ w) (w := fun _ ↦ 1) (by simp)
      ((hd.and hb).mono (fun y hy ↦
        ⟨hy.1.diff_u, fun i hm ↦ ⟨hy.1.diff_w, hy.1.ne i hm, hy.1.branch i hm, hy.2⟩⟩))

end OAI.NumberTheory.Langlands.EulerData.ZetaReg
