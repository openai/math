module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Flux
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section

open Filter Topology

lemma deriv_mul_vanish {f g : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) (hg : ContinuousAt g 0)
    (h : f 0 = 0) : HasDerivAt (fun t => f t * g t) (a * g 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [zero_add, h, zero_mul, sub_zero, smul_eq_mul, ← mul_assoc] using
    hf.tendsto_slope_zero.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)

lemma deriv_prod_log {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f i 0 * a i) 0) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) ((∏ i ∈ s, f i 0) * ∑ i ∈ s, a i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) using 1; try rfl
    ring

namespace Fisher

def beta (t : ℝ) := max (1 - t ^ 2) 0
/-- Log derivative of beta ^ 4, extended by zero. -/
def b (t : ℝ) := -(8 * t) / beta t
def b' (t : ℝ) := -(8 * (1 + t ^ 2)) / (beta t) ^ 2

variable {I : Type*} [Fintype I]

def core (x : I → ℝ) : Prop := ∀ i, 0 < beta (x i)

def ψ (x : I → ℝ) := ∏ i, (beta (x i)) ^ 2
def D (x : I → ℝ) := ψ x ^ 2

theorem beta_nonneg (t : ℝ) : 0 ≤ beta t := le_max_right ..
@[fun_prop] theorem cont_beta : Continuous beta := by unfold beta; fun_prop

lemma beta_pos_iff (t : ℝ) : 0 < beta t ↔ |t| < 1 := by
  simp [beta]

lemma beta_eq {t : ℝ} (h : 0 < beta t) : beta t = 1 - t ^ 2 := by
  unfold beta at *
  rw [lt_max_iff] at h
  exact max_eq_left (h.resolve_right (lt_irrefl _)).le

lemma b'_nonpos (t : ℝ) : b' t ≤ 0 := by
  rw [b', neg_div, neg_nonpos]
  positivity

lemma b_lower {t : ℝ} (h : 0 < beta t) : -16 ≤ b t ^ 2 + 2 * b' t := by
  unfold b b'
  field_simp
  rw [beta_eq h]
  nlinarith [sq_nonneg (t ^ 2)]

lemma beta_deriv_pos {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (h : 0 < beta (f 0)) :
    HasDerivAt (fun t => beta (f t)) (-2 * f 0 * a) 0 := by
  have hh : HasDerivAt (fun t => 1 - (f t) ^ 2) (-2 * f 0 * a) 0 := by
    convert (hf.pow 2).const_sub 1 using 1; try rfl
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [(cont_beta.continuousAt.comp hf.continuousAt).eventually (lt_mem_nhds h)]
    with t ht using beta_eq ht

lemma b_deriv {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (h : 0 < beta (f 0)) :
    HasDerivAt (fun t => b (f t)) (b' (f 0) * a) 0 := by
  convert ((hf.const_mul 8).neg.div (beta_deriv_pos hf h) h.ne') using 1 <;> try rfl
  unfold b'
  simp only [Pi.neg_apply]
  field_simp
  rw [beta_eq h]
  ring

lemma beta_sq_deriv {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) :
    HasDerivAt (fun t => beta (f t) ^ 2) (beta (f 0) ^ 2 * (b (f 0) * a / 2)) 0 := by
  rcases (beta_nonneg (f 0)).eq_or_lt with h|h
  · rw [← h]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
    have hh : 1 - f 0 ^ 2 ≤ 0 := by simpa [beta] using h.ge
    rcases hh.eq_or_lt with hh|hh
    · have hd := deriv_mul_vanish ((hf.pow 2).const_sub 1)
          (cont_beta.continuousAt.comp hf.continuousAt) hh
      rw [Function.comp_apply, ← h, mul_zero] at hd
      apply hd.congr_of_eventuallyEq
      filter_upwards with t
      rcases (beta_nonneg (f t)).eq_or_lt with he|he
      · simp [← he]
      · simp [beta_eq he, pow_two]
    apply (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [((hf.pow 2).const_sub 1).continuousAt.eventually
      (gt_mem_nhds hh)] with t ht
    change 1 - f t ^ 2 < 0 at ht
    rw [beta, max_eq_right ht.le]; norm_num
  convert (beta_deriv_pos hf h).pow 2 using 1; try rfl
  unfold b
  field_simp
  ring

@[fun_prop] lemma cont_ψ : Continuous (ψ (I := I)) := by unfold ψ; fun_prop
@[fun_prop] lemma cont_D : Continuous (D (I := I)) := by unfold D; fun_prop

lemma ψ_out {x : I → ℝ} (h : ¬ core x) : ψ x = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [le_antisymm (not_lt.mp hi) (beta_nonneg _)]; norm_num)

lemma D_out {x : I → ℝ} (h : ¬ core x) : D x = 0 := by simp [D, ψ_out h]

lemma D_nonneg (x : I → ℝ) : 0 ≤ D x := sq_nonneg _

@[simp] lemma D_zero : D (I := I) 0 = 1 := by simp [D, ψ, beta]

lemma support {f : (I → ℝ) → ℝ} (h : ∀ x, ¬ core x → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : I → ℝ) 1)
  intro x hx
  have hc : core x := by
    by_contra hc
    exact hx (h x hc)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa using ((beta_pos_iff _).mp (hc i)).le

/-- Globally continuous weighted divergences. -/
lemma cont_ψ_b (i : I) : Continuous (fun x => ψ x * b (x i)) := by
  have hb (t : ℝ) : beta t ^ 2 * b t = -(8 * t) * beta t := by
    rcases (beta_nonneg t).eq_or_lt with h|h
    · simp [← h]
    unfold b; field_simp
  classical
  let s := Finset.univ.erase i

  have e (x : I → ℝ) :
      ψ x * b (x i) =
        (∏ j ∈ s, beta (x j) ^ 2) * (-(8 * x i) * beta (x i)) := by
    unfold ψ
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, hb]
  simp_rw [e]
  fun_prop

abbrev Dir (f : (I → ℝ) → ℝ) (x v : I → ℝ) (b : ℝ) :=
  HasDerivAt (fun t : ℝ => f (x + t • v)) b 0

omit [Fintype I] in
lemma coord (x v : I → ℝ) (i : I) :
    Dir (· i) x v (v i) := by
  simpa [Dir, smul_eq_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)

lemma dir_ψ (x v : I → ℝ) :
    Dir ψ x v (ψ x * ∑ i, b (x i) * v i / 2) := by
  simpa only [Dir, ψ, zero_smul, add_zero] using deriv_prod_log
    Finset.univ (fun i t => beta ((x + t • v) i) ^ 2)
    (fun i => b (x i) * v i / 2) (fun i _ => by
      simpa only [zero_smul, add_zero] using beta_sq_deriv (coord x v i))

lemma dir_D (x v : I → ℝ) :
    Dir D x v (D x * ∑ i, b (x i) * v i) := by
  unfold Dir
  convert (dir_ψ x v).pow 2 using 1 <;> try rfl
  rw [zero_smul, add_zero, ← Finset.sum_div]
  unfold D
  ring

end Fisher
end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
