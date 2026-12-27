module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn.Bidegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm.Positive
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# Pointwise Levi forms

Also helper smoothing a maximum, and slow cutoff.
Evaluation on (v, Jv) detects positivity. We package positive squares
and the pointwise inequality for Fubini–Study metrics here.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
open Blade
open Complex (I)
open scoped ComplexConjugate

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (J : Turn E)

/-- Evaluate on (v, Jv) and take real part. -/
@[expose] def levi (v : E) : Blade E →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((eval [v, J.i v]).restrictScalars ℝ)

lemma levi_apply (v a) : levi J v a = (eval [v, J.i v] a).re := rfl

/-- Strict positivity test on the real part of a (1, 1)-form. -/
@[expose] def LeviPos (a) := ∀ v, v ≠ 0 → 0 < levi J v a

variable {J} {a b : Blade E}

lemma levi_pull {K : Turn F} {f : F →ₗ[ℝ] E} (hf : K.Respects J f) (v a) :
    levi K v (pull f a) = levi J (f v) a := by
  rw [levi_apply, eval_pull, List.map_cons, List.map_cons, List.map_nil, hf, levi_apply]

lemma LeviPos.pull {K : Turn F} {f : F →ₗ[ℝ] E} (ha : LeviPos J a)
    (hf : K.Respects J f) (hi : Function.Injective f) :
    LeviPos K (pull f a) := by
  intro v hv
  rw [levi_pull hf]
  exact ha _ ((map_ne_zero_iff _ hi).mpr hv)

lemma levi_smul_real (c : ℝ) (v a) :
    levi J v ((c:ℂ) • a) = c * levi J v a := by
  rw [levi_apply, map_smul, smul_eq_mul, Complex.re_ofReal_mul, levi_apply]

lemma LeviPos.smul {c : ℝ} (ha : LeviPos J a) (hc : 0 < c) : LeviPos J ((c:ℂ) • a) := by
  intro v hv
  rw [levi_smul_real]
  exact mul_pos hc (ha v hv)

lemma LeviPos.add (ha : LeviPos J a) (hb : LeviPos J b) : LeviPos J (a+b) := by
  intro v hv
  rw [map_add]
  exact add_pos (ha v hv) (hb v hv)

lemma LeviPos.combo {s t : ℝ} (ha : LeviPos J a) (hb : LeviPos J b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t) :
    LeviPos J ((s:ℂ) • a + (t:ℂ) • b) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simpa using hb.smul (by simpa using hst)
  intro v hv
  rw [map_add, levi_smul_real, levi_smul_real]
  exact add_pos_of_pos_of_nonneg (mul_pos h (ha v hv)) (mul_nonneg ht (hb v hv).le)

/-- Square of a (1, 0)-form. -/
@[expose] def leviSq (a : Blade E) : Blade E :=
  I • (a * bar a)

lemma leviSq_smul (c : ℂ) (a : Blade E) :
    leviSq (c • a) = ((‖c‖ ^ 2 : ℝ):ℂ) • leviSq a := by
  rw [leviSq, leviSq, bar_smul, smul_mul_assoc, mul_smul_comm, smul_smul c,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_comm]

lemma exists_blue (ha : J.Both 1 0 a) : ∃ l, J.Blue l ∧ of l = a := by
  have h : of (Blade.read a) = a := by rw [← part_one_read]; exact ha.degree
  exact ⟨_, J.blue_iff_right.mpr (h.symm ▸ ha.right), h⟩

lemma exists_red (ha : J.Both 0 1 a) : ∃ l, J.Red l ∧ of l = a := by
  obtain ⟨l, hl, h⟩ := exists_blue (J.bar_both ha)
  exact ⟨_, hl.bar, by rw [← bar_of, h, bar_bar]⟩

lemma levi_sq (ha : J.Both 1 0 a) (v) :
    levi J v (leviSq a) = 2 * ‖eval [v] a‖ ^ 2 := by
  obtain ⟨l, hl, rfl⟩ := exists_blue ha
  have h : eval [v, J.i v] (leviSq (of l)) = 2 * (l v * conj (l v)) := by
    simp [leviSq, cut_of_mul, hl _]
    linear_combination -2 * (l v) * conj (l v) * Complex.I_sq
  rw [levi_apply, h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [-Complex.ofReal_pow]

lemma LeviPos.add_sq (ha : LeviPos J a) (hb : J.Both 1 0 b) {c : ℝ} (hc : 0 ≤ c) :
    LeviPos J (a + (c:ℂ) • leviSq b) := by
  intro v hv
  rw [map_add, levi_smul_real, levi_sq hb]
  exact add_pos_of_pos_of_nonneg (ha v hv) (by positivity)

section Fubini
variable {ι : Type*} [Fintype ι]

lemma sqTotal_pos {z : ι → ℂ} (hn : ∃ i, z i ≠ 0) : 0 < ∑ i, ‖z i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := hn
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩

private lemma strict_cauchy (z w : ι → ℂ) (hw : ∃ i, w i ≠ 0)
    (hn : ∃ i, z i ≠ 0 ∧ w i = 0) :
    ‖∑ i, conj (z i) * w i‖ ^ 2 < (∑ i, ‖z i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
  classical
  obtain ⟨i, hi, h0⟩ := hn
  let s := Finset.univ.erase i
  have hs : ∑ j ∈ s, ‖w j‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [s, h0]
  have ht : ∑ j ∈ s, ‖z j‖ ^ 2 < ∑ j, ‖z j‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact lt_add_of_pos_left _ (by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h0, mul_zero, zero_add]
  have h := norm_sum_le s (fun j ↦ conj (z j) * w j)
  simp only [norm_mul, Complex.norm_conj] at h
  refine lt_of_le_of_lt ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ ‖z j‖) (fun j ↦ ‖w j‖))) ?_
  rw [hs]
  exact mul_lt_mul_of_pos_right ht (sqTotal_pos hw)

/-- Pointwise strict positivity of Fubini–Study on an immersive locus.
Use in a chart normalized to have one constant nonzero coordinate.
`l i` is the differential of coordinate i. -/
lemma strict_fubini (z : ι → ℂ) {l : ι → Blade E} (hl : ∀ i, J.Both 1 0 (l i))
    (hn : ∃ i, z i ≠ 0 ∧ l i = 0)
    (hi : ∀ v, (∀ i, eval [v] (l i) = 0) → v = 0) :
    let N := ∑ i, ‖z i‖ ^ 2
    LeviPos J (((N⁻¹:ℝ):ℂ) • (∑ i, leviSq (l i)) +
      ((-(N⁻¹ ^ 2):ℝ):ℂ) • leviSq (∑ i, conj (z i) • l i)) := by
  intro N v hv
  obtain ⟨i, hz, h0⟩ := hn
  have hpos : 0 < N := sqTotal_pos ⟨i, hz⟩
  let w j := eval [v] (l j)
  have hw : ∃ j, w j ≠ 0 := not_forall.mp fun h ↦ hv (hi _ h)
  have hlt : ‖∑ j, conj (z j) * w j‖ ^ 2 < N * ∑ j, ‖w j‖ ^ 2 :=
    strict_cauchy _ _ hw ⟨i, hz, by simp [w, h0]⟩
  have ht := J.bi.both_sum (s := Finset.univ) fun j _ ↦ (hl j).smul (conj (z j))
  rw [map_add, levi_smul_real, levi_smul_real, levi_sq ht]
  simp only [map_sum, levi_sq (hl _), map_smul, smul_eq_mul, ← Finset.mul_sum]
  field_simp
  rw [zero_mul]
  exact mul_pos (by norm_num) (sub_pos.mpr hlt)

end Fubini


lemma levi_axis [FiniteDimensional ℝ E] (g : Herm J) (k) :
    levi J (g.axis k) g.ω = 1 := by
  rw [levi_apply, ← g.symp_eq, ← g.dual_eq, g.dual_axis, _root_.ite_eq_left rfl, Complex.one_re]

/-- Rough bound sufficient to construct cutoffs. -/
lemma length_le [FiniteDimensional ℝ E] (g : Herm J) (ha : J.Both 1 0 a)
    (hb : ∀ v, levi J v (leviSq a) ≤ levi J v g.ω) :
    g.length a ≤ Module.finrank ℝ E + (1 : ℝ) := by
  obtain ⟨l, -, rfl⟩ := exists_blue ha
  have he : g.length (of l)^2 ≤ Module.finrank ℝ E := by
    rw [g.length_sq, g.h_of, Complex.re_sum, ← Herm.card_ax J]
    refine le_trans (b := ∑ _ : Herm.Ax E, (1 : ℝ)) (Finset.sum_le_sum fun k _ ↦ ?_) (by simp)
    specialize hb (g.axis k)
    rw [levi_axis, levi_sq ha] at hb
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp at hb
    linarith
  nlinarith

section Bend

open Real Filter
open scoped Topology ContDiff

/-- Smooth convex function rounding a positive part. -/
def bend (t : ℝ) := ∫ s in (0:ℝ)..t, smoothTransition s

lemma hasDerivAt_bend (t) : HasDerivAt bend (smoothTransition t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable ..)
    (smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    smoothTransition.continuousAt

lemma deriv_bend : deriv bend = smoothTransition :=
  funext fun t ↦ (hasDerivAt_bend t).deriv

lemma bend_smooth : ContDiff ℝ ∞ bend :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_bend t).differentiableAt, by
    rw [deriv_bend]
    exact smoothTransition.contDiff⟩

lemma deriv_transition_left {t} (ht : t < 0) : deriv smoothTransition t = 0 := by
  have e : smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 :=
    (gt_mem_nhds ht).mono fun _ hu ↦ smoothTransition.zero_of_nonpos hu.le
  rw [e.deriv_eq, deriv_const]

lemma deriv_transition_right {t} (ht : 1 < t) : deriv smoothTransition t = 0 := by
  have e : smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 :=
    (lt_mem_nhds ht).mono fun _ hu ↦ smoothTransition.one_of_one_le hu.le
  rw [e.deriv_eq, deriv_const]

/-- Curvature formula for a smoothed max `x + bend (y-x)`,
given curvatures `a, b`, difference `t`, and ∂ value `l` thereof. -/
@[expose] def blend (a b : Blade E) (t : ℝ) (l : Blade E) :=
  a + ((smoothTransition t : ℂ) • (b-a) +
    ((deriv smoothTransition t : ℝ) : ℂ) • leviSq l)

lemma LeviPos.blend {l} (ha : LeviPos J a) (hb : LeviPos J b) (t)
    (hl : J.Both 1 0 l) : LeviPos J (blend a b t l) := by
  have h := ha.combo hb (sub_nonneg.mpr (smoothTransition.le_one t))
    (smoothTransition.nonneg t) (by linarith)
  rw [VK.blend, ← add_assoc]
  apply LeviPos.add_sq _ hl smoothTransition.monotone.deriv_nonneg
  convert h using 1
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
  abel

lemma blend_left {t} (ht : t < 0) (a b l : Blade E) : blend a b t l = a := by
  simp [blend, smoothTransition.zero_of_nonpos ht.le, deriv_transition_left ht]

lemma blend_right {t} (ht : 1 < t) (a b l : Blade E) : blend a b t l = b := by
  simp [blend, smoothTransition.one_of_one_le ht.le, deriv_transition_right ht]

lemma slow_cutoff (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (g : ℝ → ℝ) (b : ℝ), ContDiff ℝ ∞ g ∧
      (∀ x, g x ∈ Set.Icc 0 1) ∧ (∀ x ≤ a, g x = 1) ∧ (∀ x > b, g x = 0) ∧
      ∀ x, ‖deriv g x‖ ≤ ε := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hd := (contDiff_infty_iff_deriv.mp hs).2.continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    hd.continuousOn
  have hB0 := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hb x : ‖deriv smoothTransition x‖ ≤ B := by
    rcases lt_or_ge x 0 with hx|hx
    · simpa [deriv_transition_left hx] using hB0
    rcases lt_or_ge 1 x with hy|hy
    · simpa [deriv_transition_right hy] using hB0
    exact hB x ⟨hx, hy⟩
  let d := ε / (B+1)
  have hp : 0 < d := by unfold d; positivity
  let f := fun x ↦ d*(x-a)
  refine ⟨fun x ↦ 1-smoothTransition (f x), a+1/d, ?_, ?_, ?_, ?_, ?_⟩
  · unfold f
    fun_prop
  · exact fun x ↦ ⟨sub_nonneg.mpr (smoothTransition.le_one _),
      sub_le_self _ (smoothTransition.nonneg _)⟩
  · intro x hx
    dsimp only
    rw [smoothTransition.zero_of_nonpos (show f x ≤ 0 from
      mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hx)), sub_zero]
  · intro x hx
    dsimp only
    rw [smoothTransition.one_of_one_le, sub_self]
    rw [show f x = d*(x-a) from rfl, ← div_le_iff₀' hp]
    linarith
  · intro x
    have hf : HasDerivAt f d x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul d
    change ‖deriv (fun x ↦ 1 - (smoothTransition ∘ f) x) x‖ ≤ ε
    rw [((((hs.differentiable (by simp)) (f x)).hasDerivAt.comp x hf).const_sub 1).deriv,
      norm_neg, norm_mul, Real.norm_of_nonneg hp.le]
    calc
      _ ≤ (B+1) * d :=
        mul_le_mul_of_nonneg_right ((hb _).trans (by linarith)) hp.le
      _ = ε := by unfold d; field_simp

end Bend
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK
