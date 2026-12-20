module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Laplace
public import OAI.NumberTheory.HeckeWeil.E1.Hadamard
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# Bounded Laplace remainders from gamma and zeros

Accounting in the integrated explicit formula for the archimedean
place and noncentral zeros. For an entire completed function in
centered coordinates with RH, noncentral zeros lead to bounded cosine
remainders. Central zeros give instead the main quadratic term.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

open OAI.NumberTheory.HeckeWeil.E1

/-- Laplace interpolation points. -/
def Grid (s : ℝ) : Prop := ∃ n : ℕ, s = 2 * (n+1)

lemma Grid.gt_one {s : ℝ} (h : Grid s) : 1 < s := by
  obtain ⟨n,rfl⟩ := h
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma Grid.pos {s : ℝ} (h : Grid s) : 0 < s := zero_lt_one.trans h.gt_one

/-- Laplace of a bounded remainder. -/
def Remainder (v : ℝ → ℝ) : Prop :=
  ∃ (f : ℝ → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) ∧ ∀ s, Grid s → Lap s f (v s)

lemma Remainder.of_series {ι : Type*} [Countable ι]
    {v : ℝ → ℝ} (f : ι → ℝ → ℝ) (w : ι → ℝ → ℝ) {b : ι → ℝ}
    (hb : Summable b) (hf : ∀ i x, |f i x| ≤ b i)
    (hw : ∀ s, Grid s → HasSum (fun i => w i s) (v s))
    (hl : ∀ s, Grid s → ∀ i, Lap s (f i) (w i s)) :
    Remainder v := by
  refine ⟨fun x => ∑' i, f i x, ∑' i, b i, fun x => ?_, fun s hs =>
    Lap.tsum hs.gt_one (hl s hs) hb (fun i x => ?_) (hw s hs)⟩
  · have h : Summable (fun i => f i x) := hb.of_norm_bounded (fun i => hf i x)
    exact (norm_tsum_le_tsum_norm h.norm).trans (h.norm.tsum_le_tsum (fun i => hf i x) hb)
  · exact (hf i x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hf i x))
      (one_le_exp (abs_nonneg _)))

/-! ## Gamma -/

/-- Log derivative of gamma factor. Parameters c=d=1 (complex), c=1/2 d=2 (real). -/
def arch (c d s : ℝ) : ℝ :=
  (Complex.digamma (((s:ℂ) + c) / d)).re / d

lemma arch_step {c d s : ℝ} (hd : 0 < d) (h : 0 < s+c) :
    arch c d (s+d) = arch c d s + 1/(s+c) := by
  let x := (s+c)/d
  have hx : (x:ℂ) = ((s:ℂ)+c)/d := by unfold x; push_cast; rfl
  have hz (m : ℕ) : x ≠ -(m:ℝ) :=
    ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt (div_pos h hd)).ne'
  unfold arch
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [show ((s:ℂ)+d+c)/d = x+1 by rw [hx]; field_simp; ring, ← hx,
    Complex.digamma_apply_add_one _ (fun m => by exact_mod_cast hz m),
    Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re, add_div]
  congr 1
  unfold x
  rw [inv_div]
  field_simp

lemma kernel_telescope {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    HasSum (fun m : ℕ => 1/(c+m*d) - 1/(c+m*d+d)) (1/c) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m => sub_nonneg.mpr ?_) _).mpr ?_
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have h : Tendsto (fun m : ℕ => 1/(c+m*d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ c
        (tendsto_natCast_atTop_atTop.atTop_mul_const' hd))
    have e (m : ℕ) : c + m*d+d = c + ((m+1:ℕ):ℝ)*d := by push_cast; ring
    simp_rw [e, Finset.sum_range_sub', Nat.cast_zero, zero_mul, add_zero]
    simpa using h.const_sub (1/c)

lemma arch_sum {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (k : ℕ) :
    HasSum (fun m : ℕ => 1/(c+m*d) - 1/(c+m*d+k*d))
      (arch c d (k*d) - arch c d 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := kernel_telescope (by positivity : 0 < k*d+c) hd
    rw [Nat.cast_succ, add_mul, one_mul, arch_step hd (by positivity), add_sub_right_comm]
    refine (ih.add h).congr_fun fun m => ?_
    rw [show k*d+c+m*d = c+m*d+k*d by ring, ← add_assoc]
    ring

lemma summable_arch {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Summable (fun m : ℕ => 1/(c+m*d)^2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((kernel_telescope hc hd).summable.mul_left (1/c + 1/d))
  generalize hr : c + m*d = r
  have hp : 0 < r := hr ▸ by positivity
  field_simp
  subst r
  nlinarith [show 0 ≤ (m:ℝ)*d*d by positivity]

lemma arch_remainder {c d : ℝ} (hc : 0 < c) (hd : d = 1 ∨ d = 2) :
    Remainder (fun s => arch c d s - arch c d 0) := by
  have hd' : 0 < d := by rcases hd with rfl|rfl <;> norm_num
  let r (m : ℕ) := c + m*d
  have hr (m) : 0 < r m := by unfold r; positivity
  refine Remainder.of_series (fun m x => (1-exp (-r m * |x|)) / (r m)^2)
    (fun m s => 1/r m - 1/(r m+s)) (summable_arch hc hd') ?_ ?_ ?_
  · intro m x
    have he : exp (-r m * |x|) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr m).le) (abs_nonneg x))
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) (sq_nonneg _)
  · intro s hs
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, s = k*d := by
      obtain ⟨n,rfl⟩ := hs
      rcases hd with rfl|rfl
      · exact ⟨2*(n+1), by push_cast; ring⟩
      · exact ⟨n+1, by push_cast; ring⟩
    exact arch_sum hc hd' k
  · intro s hs m
    have hs' := hs.pos
    have hm := hr m
    refine ((((Lap.one hs').sub (Lap.exponential hs' (show -r m < s by linarith))).div
      ((r m)^2))).congr ?_ ?_ ?_
    · fun_prop (disch := positivity)
    · intro x hx
      simp only [abs_of_pos (mem_Ioi.mp hx)]
    · rw [sub_neg_eq_add, add_comm s]
      field_simp
      ring

/-! ## Zeros -/

/-- Properties of a centered completion. -/
structure Spectral (X : ℂ → ℂ) (m : ℕ) : Prop where
  diff : Differentiable ℂ X
  symmetry : ∃ e : ℂ, e ≠ 0 ∧ ∀ z, X (-z) = e * X z
  zeros : ∀ z, X z = 0 → z.re = 0
  growth : SmallGrowth X
  center : analyticOrderNatAt X 0 = m

namespace Spectral

variable {X : ℂ → ℂ} {m : ℕ} (h : Spectral X m)

include h

lemma ne {z : ℂ} (hne : z.re ≠ 0) : X z ≠ 0 := fun e => hne (h.zeros z e)

lemma entire : Entire X := ⟨h.diff, 1, h.ne (by simp)⟩

lemma neg (z : ℂ) : logDeriv X (-z) = -logDeriv X z := by
  obtain ⟨e,he,hX⟩ := h.symmetry
  rw [← logDeriv_const_mul (f := X) z e he, ← funext hX, logDeriv_apply,
    logDeriv_apply, deriv_comp_neg, neg_div, neg_neg]

lemma zeros_sum {s : ℝ} (hs : 0 < s) :
    HasSum (fun r : Root X => s/(s^2 + r.val.im^2)) (logDeriv X s).re := by
  let d (R : ℝ) := h.entire.disk s (4*R)
  have hc : Tendsto d atTop atTop :=
    (h.entire.tendsto_disk _).comp (tendsto_id.const_mul_atTop (by norm_num))
  have hm : Monotone (fun A : Finset (Root X) => ∑ r ∈ A, s/(s^2 + r.val.im^2)) :=
    fun _ _ hl => Finset.sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => by positivity)
  apply (tendsto_iff_tendsto_subseq_of_monotone hm hc).mpr
  have ht := h.entire.approx h.growth (a := s) (b := -s) (h.ne (by simp [hs.ne']))
    (h.ne (by simp [hs.ne']))
  rw [h.neg] at ht
  have ht' := (Complex.continuous_re.continuousAt.tendsto.comp ht).div_const 2
  rw [Complex.sub_re, Complex.neg_re, sub_neg_eq_add, add_self_div_two] at ht'
  refine ht'.congr' (Eventually.of_forall fun R => ?_)
  simp only [Function.comp_apply, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Complex.inv_re, Complex.normSq_apply, h.zeros _ r.zero, ← sq]
  ring

lemma summable_zeros : Summable (fun r : Root X => 2/(r.val.im^2)) := by
  refine summable_of_isBigO (h.zeros_sum zero_lt_one).summable
    (Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩)
  have hf : {r : Root X | dist r.val 0 ≤ 1}.Finite :=
    h.entire.finite (isCompact_closedBall 0 1)
  filter_upwards [hf.compl_mem_cofinite] with r hr
  have hsq : 1 < r.val.im^2 := by
    have hr' : 1 < ‖r.val‖ := by
      simpa using (not_le.mp (show ¬ dist r.val 0 ≤ 1 from hr))
    have hv := Complex.sq_norm r.val
    rw [Complex.normSq_apply, h.zeros _ r.zero] at hv
    nlinarith
  have hp : 0 < r.val.im^2 := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  field_simp
  rw [div_le_iff₀ hp]
  linarith

lemma center_sum (s : ℝ) :
    HasSum (fun r : Root X => if r.val = 0 then 1/s else 0) (m/s) := by
  have he : (m:ℝ)/s = ∑ r ∈ Root.atVal X 0, (if r.val = 0 then 1/s else 0) := by
    rw [Finset.sum_congr (g := fun _ => 1/s) rfl (fun r hr => ite_eq_left (Root.mem_atVal.mp hr)),
      Finset.sum_const, nsmul_eq_mul, Root.card_atVal, h.center]
    ring
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (fun r hr => ite_eq_right (Root.mem_atVal.not.mp hr))


lemma zeros_remainder :
    Remainder (fun s => (logDeriv X s).re - m/s) := by
  let := h.entire.countable
  refine Remainder.of_series
    (fun (r : Root X) x => (1-cos (r.val.im*x))/(r.val.im^2))
    (fun r s => s/(s^2+r.val.im^2) - if r.val = 0 then 1/s else 0)
    h.summable_zeros ?_ (fun s hs => (h.zeros_sum hs.pos).sub (h.center_sum s)) ?_
  · intro r x
    rw [abs_div, abs_of_nonneg (sq_nonneg r.val.im)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    linarith [neg_one_le_cos (r.val.im*x)]
  · intro s hs r
    convert (((Lap.one hs.pos).sub (Lap.cosine hs.pos r.val.im)).div (r.val.im^2)) using 1
    have := hs.pos
    split
    · rename_i e
      rw [e, Complex.zero_im]
      norm_num
      field_simp
      ring
    · rename_i e
      rw [sub_zero]
      have hi : r.val.im ≠ 0 := fun ez => e (Complex.ext (h.zeros _ r.zero) ez)
      field_simp
      ring

end Spectral

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
