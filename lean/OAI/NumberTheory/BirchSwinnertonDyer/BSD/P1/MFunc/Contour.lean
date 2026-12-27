module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Heights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Clear
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Vertical
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The signed-divisor contour formula

For suitable `f` satisfying the Hadamard expansion and `H` entire
with a bound on the strip `-1 ≤ re ≤ 2` with decay like `1/(1 + |im|)^2`, we compute
`∑ ord_f(a) H(a)` by integrating `H f'/f` on a rectangle and retreating to
infinity at heights chosen using the local zero-count estimate.
Then use reflection; and transfer the endpoint terms to the geometric side.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
open Set Filter Topology MeasureTheory Complex
open scoped ComplexConjugate Real

/-! ### Rectangular contour -/

variable {H : ℂ → ℂ} {f : MFunc} {a b c d : ℝ}

private lemma rect_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, ContinuousOn (g i) (rectBoundary a b c d)) :
    rectIntegral a b c d (fun z => ∑ i ∈ s, g i z) =
      ∑ i ∈ s, rectIntegral a b c d (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rectIntegral]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    rw [rectIntegral_add h.1 (continuousOn_finsetSum s h.2), ih h.2]

private lemma box (a b c d : ℝ) : IsCompact (Icc a b ×ℂ Icc c d) :=
  isCompact_Icc.reProdIm isCompact_Icc

private lemma residues (hh : Differentiable ℂ H) (hab : a ≤ b) (hcd : c ≤ d)
    (hn : ∀ z ∈ rectBoundary a b c d, f.ord z = 0) :
    rectIntegral a b c d (fun z => H z * logDeriv f z) =
      2 * π * I * ∑ s ∈ f.cuts (box a b c d), (f.ord s : ℂ) * H s := by
  let t := f.cuts (box a b c d)
  have hout {s} (hs : s ∈ t) : s ∉ rectBoundary a b c d :=
    mt (hn s) (mem_cuts.mp hs).2
  let g (z) := H z * logDeriv (f.remainder t) z
  have hg : DifferentiableOn ℂ g (Icc a b ×ℂ Icc c d) := by
    intro z hz
    have hx := f.ord_rem_cuts (box a b c d) hz
    have ha := analyticAt hx
    exact ((hh z).mul
      (ha.deriv.div ha (ord_zero.mp hx)).differentiableAt).differentiableWithinAt
  let k (s z) := (f.ord s : ℂ) * (H z / (z-s))
  have hk (s) (hs : s ∈ t) : ContinuousOn (k s) (rectBoundary a b c d) :=
    continuousOn_const.mul (hh.continuous.continuousOn.div
      (continuousOn_id.sub continuousOn_const) fun z hz =>
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hz (hout hs)))
  have he : EqOn (fun z => H z * logDeriv f z)
      (fun z => g z + ∑ s ∈ t, k s z) (rectBoundary a b c d) := by
    intro z hz
    dsimp [g, t]
    rw [log_rem_cuts _ _ (rectBoundary_subset hab hcd hz), reg_eq (hn z hz),
      mul_sub, ← add_sub_right_comm]
    simp [k, div_eq_mul_inv, mul_left_comm _ (H z), Finset.mul_sum]
  rw [rectIntegral_congr he,
    rectIntegral_add (hg.continuousOn.mono (rectBoundary_subset hab hcd))
      (continuousOn_finsetSum t hk), rect_sum t hk,
    rectIntegral_zero (by rwa [uIcc_of_le hab, uIcc_of_le hcd]), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨hre, him⟩ := (mem_cuts.mp hs).1
  have ho := hout hs
  rw [rectBoundary, uIcc_of_le hab, uIcc_of_le hcd] at ho
  have hr : s.re ∈ Ioo a b :=
    ⟨hre.1.lt_of_ne fun e => ho (.inr ⟨Or.inl e.symm, him⟩),
      hre.2.lt_of_ne fun e => ho (.inr ⟨Or.inr e, him⟩)⟩
  have hi : s.im ∈ Ioo c d :=
    ⟨him.1.lt_of_ne fun e => ho (.inl ⟨hre, Or.inl e.symm⟩),
      him.2.lt_of_ne fun e => ho (.inl ⟨hre, Or.inr e⟩)⟩
  unfold k
  rw [rectIntegral_const_mul, rectIntegral_cauchy hr hi hh.differentiableOn, mul_left_comm]

/-! ### Passage to infinity -/

public structure Test (H : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ H
  bound : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖H z‖ ≤ C / (1 + |z.im|)^2

private lemma support (hf : f.Had) {a} (ha : f.ord a ≠ 0) : a.re ∈ Icc (-1) 2 :=
  Icc_subset_Icc (by norm_num) (by norm_num) (hf.support ha)

private lemma Test.summable (h : Test H) (hf : f.Had) :
    Summable fun a => (f.ord a : ℂ) * H a := by
  obtain ⟨C, _, hC⟩ := h.bound
  apply (hf.summable_abs.mul_left C).of_norm_bounded
  intro a
  by_cases ha : f.ord a = 0
  · simp [ha]
  rw [norm_mul, norm_intCast]
  refine (mul_le_mul_of_nonneg_left (hC _ (support hf ha))
    (abs_nonneg _)).trans_eq ?_
  ring

variable {m : ℂ → ℕ}

private lemma vanishes (h : Test H) (hf : f.Had) (hr : f.BoundRight)
    (hl : Light m) (hm : f.mass ≤ m)
    (hc : 0 < c) {y : ℝ → ℝ} (hg : ∀ t, Gap m c (y t))
    (hy : Tendsto (fun t => |y t|) atTop atTop) :
    Tendsto (fun t => ∫ x : ℝ in -1..2,
      H (x + I * y t) * logDeriv f (x + I * y t)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := hf.horizontal hr hl hm hc
  obtain ⟨C, hC, bh⟩ := h.bound
  have ht : Tendsto (fun t => 2 + |y t|) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) hy
  have ht' : Tendsto (fun t => lcost (y t) / (2 + |y t|)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have ht'' := ((ht'.pow 2).const_mul (4*C*B)).mul_const |2- -1|
  rw [zero_pow (by decide), mul_zero, zero_mul] at ht''
  refine squeeze_zero_norm (fun t =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_) ht''
  let z := x + I * y t
  have hz : z.re ∈ Icc (-1) 2 := by
    rw [← uIcc_of_le (by norm_num)]
    simpa [z] using uIoc_subset_uIcc hx
  have hi : z.im = y t := by simp [z]
  have hz' : ‖H z‖ ≤ 4*C / (2 + |y t|)^2 := by
    refine (bh z hz).trans ?_
    rw [hi, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (y t)]) hC.le
  rw [norm_mul]
  refine (mul_le_mul hz' (hb _ (hg t) z hz hi) (by positivity) (by positivity)).trans_eq ?_
  rw [div_pow]
  ring

private def LD (f : MFunc) (H : ℂ → ℂ) (x y : ℝ) :=
  H (x + I*y) * logDeriv f (x + I*y)

private lemma contour_aux (h : Test H) (hf : f.Had) (hr : f.BoundRight)
    (hl : Light m) (hm : f.mass ≤ m)
    (hri : Integrable (LD f H 2)) (hle : Integrable (LD f H (-1))) :
    2 * π * (∑' a, (f.ord a : ℂ) * H a) =
      (∫ y, LD f H 2 y) - ∫ y, LD f H (-1) y := by
  obtain ⟨c, hc, hg⟩ := hl.heights
  choose v hvb hv using hg
  let u (t) := v (-t-1)
  have hu (t) : Gap m c (u t) := hv _
  have ht : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun t => (hvb t).1) tendsto_id
  have hb : Tendsto u atTop atBot :=
    tendsto_atBot_mono (fun t => by simpa [u] using (hvb (-t-1)).2) tendsto_neg_atTop_atBot
  let s (t) := f.cuts (box (-1) 2 (u t) (v t))
  have hs (a) (ha : (f.ord a : ℂ) * H a ≠ 0) : ∀ᶠ t in atTop, a ∈ s t := by
    have h0 : f.ord a ≠ 0 := by intro e; simp [e] at ha
    filter_upwards [hb.eventually (eventually_le_atBot a.im),
      ht.eventually (eventually_ge_atTop a.im)] with t h₁ h₂
    exact mem_cuts.mpr ⟨⟨support hf h0, h₁, h₂⟩, h0⟩
  have h₁ := (tendsto_parts (h.summable hf).hasSum hs).const_mul (2 * π * I)
  have h₂ := vanishes h hf hr hl hm hc hu (tendsto_abs_atBot_atTop.comp hb)
  have h₃ := vanishes h hf hr hl hm hc hv (tendsto_abs_atTop_atTop.comp ht)
  have h₄ := (intervalIntegral_tendsto_integral hri hb ht).const_mul I
  have h₅ := (intervalIntegral_tendsto_integral hle hb ht).const_mul I
  have hlim := ((h₂.sub h₃).add h₄).sub h₅
  rw [sub_zero, zero_add, ← mul_sub] at hlim
  apply mul_left_cancel₀ I_ne_zero
  rw [← mul_assoc, mul_comm I]
  refine tendsto_nhds_unique_of_eventuallyEq h₁ hlim ?_
  filter_upwards [hb.eventually (eventually_le_atBot 0), ht.eventually (eventually_ge_atTop 0)]
    with t h₁ h₂
  refine (residues h.diff (by norm_num) (h₁.trans h₂) (fun z hz => ?_)).symm
  rcases hz with ⟨_, h⟩ | ⟨h, _⟩
  · rcases (show z.im = u t ∨ z.im = v t from h) with he | he
    · exact (hu t).ord_zero hc hm he
    · exact (hv t).ord_zero hc hm he
  · apply hf.ord_zero
    rcases (show z.re = -1 ∨ z.re = 2 from h) with he | he
    · exact .inr he.le
    · exact .inl he.ge

/-- The signed-divisor contour formula (reflection-symmetric version). -/
public theorem Had.contour (hf : f.Had) (he : f.FE) (hr : f.BoundRight)
    (hl : Light m) (hm : f.mass ≤ m) (h : Test H)
    (hs : ∀ z : ℂ, H (1 - conj z) = conj (H z))
    (hi : Integrable (fun y => H (rt y) * logDeriv f (rt y))) :
    HasSum (fun a => (f.ord a : ℂ) * H a)
      (((∫ y, H (rt y) * logDeriv f (rt y)).re / π : ℝ) : ℂ) := by
  have eq : LD f H (-1) = fun y => -conj (LD f H 2 y) := by
    funext y
    have hy : ((-1 : ℝ) : ℂ) + I*y = 1 - conj (((2 : ℝ) : ℂ) + I*y) := by
      apply Complex.ext <;> norm_num
    rw [LD, LD, hy, hs, he.log_reflect (hf.ord_zero (by left; simp)), map_mul, mul_neg]
  have rv : (fun y => H (rt y) * logDeriv f (rt y)) = LD f H 2 := by
    funext; simp [LD, rt]
  rw [rv] at hi ⊢
  have hle : Integrable (LD f H (-1)) := by
    rw [eq]
    exact (conjCLE.toContinuousLinearMap.integrable_comp hi).neg
  have haux := contour_aux h hf hr hl hm hi hle
  rw [eq, integral_neg, integral_conj, sub_neg_eq_add, add_conj] at haux
  apply (h.summable hf).hasSum_iff.mpr
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num) hp : (2*π : ℂ) ≠ 0)
  rw [haux]
  push_cast
  field_simp

public theorem Had.contour_clear (n : ℕ) (hf : f.Had) (he : f.FE)
    (hr : (f / poleFactor n).BoundRight)
    (hl : Light m) (hm : (f / poleFactor n).mass ≤ m)
    (h : Test H) (hs : ∀ z : ℂ, H (1 - conj z) = conj (H z))
    (hi : Integrable (fun y => H (rt y) * logDeriv (f / poleFactor n : MFunc) (rt y))) :
    (∑' a, (f.ord a : ℂ) * H a).re = n * (H 0 + H 1).re +
      (∫ y, H (rt y) * logDeriv (f / poleFactor n : MFunc) (rt y)).re / π := by
  have he' : (f / poleFactor n).FE := by
    rw [div_eq_mul_inv]
    exact he.mul (poleFactor_fe n).inv
  have h' := (poleFactor_sum n H).add
    ((hf.div (poleFactor_had n)).contour he' hr hl hm h hs hi)
  have h'' := h'.congr_fun (show ∀ a, (f.ord a : ℂ) * H a = _ from fun _ => by simp [sub_mul])
  rw [h''.tsum_eq]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc
