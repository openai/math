module

public import OAI.NumberTheory.BSD.C11.G.Balanced
import OAI.NumberTheory.BSD.C11.G.PlaneTest
import OAI.NumberTheory.BSD.C11.Tag.Basic
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C11.G

namespace Shift
open Plane

variable (X : Plane)

private def adj : Plane := (X 0 0 + X 1 1) • 1 - X

private lemma adj_00 : adj X 0 0 = X 1 1 := by simp [adj]
private lemma adj_11 : adj X 1 1 = X 0 0 := by simp [adj]
private lemma adj_01 : adj X 0 1 = -(X 0 1) := by simp [adj]
private lemma adj_10 : adj X 1 0 = -(X 1 0) := by simp [adj]

private lemma inv_adj : X⁻¹ = X.det⁻¹ • adj X := by
  apply Herm.mat_injective
  rw [Herm.mat_inv, Matrix.inv_def, Ring.inverse_eq_inv, Herm.det_eq, Herm.mat_smul,
    Matrix.adjugate_fin_two]
  congr 1
  ext k l
  fin_cases k <;> fin_cases l
  · exact (adj_00 X).symm
  · exact (adj_01 X).symm
  · exact (adj_10 X).symm
  · exact (adj_11 X).symm

public lemma measurable_inv : Measurable (fun X : Plane => X⁻¹) := by
  have h : Continuous adj :=
    (((Herm.continuous_apply 0 0).add (Herm.continuous_apply 1 1)).smul continuous_const).sub
      continuous_id
  simp_rw [inv_adj]
  exact Herm.continuous_det.measurable.inv.smul h.measurable

public lemma det : X.det = X 0 0 * X 1 1 - X 0 1 ^ 2 := by
  rw [Herm.det_eq, Matrix.det_fin_two, pow_two, X.symm 1 0]

variable (d : Bool) (N : ℕ) (T : Plane)

/-- Signed scalar shift. -/
@[expose] public def sign (d : Bool) (N : ℕ) : ℝ := if d then -N else N

private lemma matrix_00 : matrix d N T 0 0 = sign d N + T 0 0 := by
  cases d <;> simp [matrix, sign, twist]
private lemma matrix_11 : matrix d N T 1 1 = -sign d N + T 1 1 := by
  cases d <;> simp [matrix, sign, twist]
private lemma matrix_01 : matrix d N T 0 1 = T 0 1 := by
  simp [matrix, twist]

public lemma rank_formula :
    rank d N T = N^2 + sign d N * (T 0 0 - T 1 1) - T.det := by
  rw [rank, det, det, matrix_00, matrix_11, matrix_01, sign]
  split <;> ring

private lemma rank_tendsto : Tendsto (fun n => rank d n T) atTop atTop := by
  let c := (if d then -1 else (1:ℝ)) * (T 0 0 - T 1 1)
  have h (n : ℕ) : rank d n T = (n:ℝ) * ((n:ℝ) + c) - T.det := by
    rw [rank_formula, sign]
    unfold c
    split <;> ring
  simp_rw [h]
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simp_rw [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ (h₁.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ h₁))

private lemma adj_i :
    adj (matrix d N T) (i d) (i d) = -N + T (j d) (j d) := by
  cases d <;> simp [adj_00, adj_11, matrix_00, matrix_11, sign]

private lemma adj_j :
    adj (matrix d N T) (j d) (j d) = N + T (i d) (i d) := by
  cases d <;> simp [adj_00, adj_11, matrix_00, matrix_11, sign]

/-- Outward signs, rank bounded below, and small remainder. -/
public structure Safe (d : Bool) (N : ℕ) (β ε : ℝ) (T : Plane) : Prop where
  rank_ge : 1 ≤ rank d N T
  posA : 0 < ⟪A d, (matrix d N T)⁻¹⟫
  negB : ⟪B d, (matrix d N T)⁻¹⟫ < 0
  rem : (1 - β) * T 0 1 ^ 2 / rank d N T ≤ ε

public lemma eventually_safe (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Safe d n β ε T := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [
    (rank_tendsto d T).eventually_ge_atTop 1,
    (rank_tendsto d T).eventually_ge_atTop ((1 - β) * T 0 1 ^ 2 / ε),
    (hn.const_mul_atTop (show 0 < 1 - b^2 by norm_num [b])).eventually_gt_atTop
      (T (j d) (j d) + b^2 * T (i d) (i d)),
    (hn.const_mul_atTop (show 0 < b⁻¹^2 - 1 by norm_num [b])).eventually_gt_atTop
      (-(T (j d) (j d) + b⁻¹^2 * T (i d) (i d)))] with n hr hε' hA hB
  have hr' : 0 < rank d n T := one_pos.trans_le hr
  have hdet : (matrix d n T).det⁻¹ < 0 := inv_neg''.mpr (neg_pos.mp hr')
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [inv_adj, real_inner_smul_right (F := Plane), inner_A, adj_i, adj_j]
    apply mul_pos_of_neg_of_neg hdet
    linear_combination hA
  · rw [inv_adj, real_inner_smul_right (F := Plane), inner_B, adj_i, adj_j]
    apply mul_neg_of_neg_of_pos hdet
    linear_combination hB
  · rw [div_le_iff₀ hr', mul_comm ε]
    exact (div_le_iff₀ hε).mp hε'

variable {d N} {β ε : ℝ} {t : Tag}

private lemma score_adj (v : ℝ) :
    score d N t v = t.g + (v / rank d N t.T) • adj (matrix d N t.T) := by
  rw [score, inv_adj, smul_smul, rank, div_eq_mul_inv, inv_neg, mul_neg, neg_smul, sub_eq_add_neg]

private lemma score_00 (h : Safe d N β ε t.T) (v : ℝ) :
    rank d N t.T * score d N t v 0 0 =
      rank d N t.T * t.g 0 0 + v * (-sign d N + t.T 1 1) := by
  have hr := one_pos.trans_le h.rank_ge
  rw [score_adj, Herm.add_apply, Herm.smul_apply, smul_eq_mul, adj_00, matrix_11, mul_add,
    ← mul_assoc, mul_div_cancel₀ _ hr.ne']

public lemma diff_00 (h : Safe false N β ε t.T) (k : Safe true N β ε t.T) (v : ℝ) :
    rank false N t.T * score false N t v 0 0 - rank true N t.T * score true N t v 0 0 =
      2 * N * (t.g 0 0 * t.T 0 0 - t.g 0 0 * t.T 1 1 - v) := by
  rw [score_00 h, score_00 k, rank_formula, rank_formula]
  simp only [sign, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma penalty_adj (g X : Plane) (β c : ℝ) :
    penalty β (g + c • adj X) = penalty β g + c * pair β g X +
      c^2 * (X.det + (1 - β) * X 0 1 ^ 2) := by
  simp only [penalty, pair, Herm.add_apply, Herm.smul_apply, smul_eq_mul, det, adj_00, adj_11, adj_01]
  ring

private lemma pair_matrix (g T : Plane) (β : ℝ) :
    pair β g (matrix d N T) = pair β g T + sign d N * (g 0 0 - g 1 1) := by
  rw [pair, matrix_00, matrix_11, matrix_01, pair]
  ring

private lemma penalty_le (h : Safe d N β ε t.T) (v : ℝ) :
    rank d N t.T * penalty β (score d N t v)
      ≤ rank d N t.T * penalty β t.g + v * pair β t.g (matrix d N t.T) - v^2 + ε * v^2 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.rem (sq_nonneg v)))
  apply le_of_eq
  have hr := one_pos.trans_le h.rank_ge
  rw [score_adj, penalty_adj, matrix_01,
    show (matrix d N t.T).det = -rank d N t.T from (neg_neg _).symm]
  field_simp
  ring

public lemma sum_penalty_le (h : Safe false N β ε t.T) (k : Safe true N β ε t.T) (v : ℝ) :
    rank false N t.T * penalty β (score false N t v) +
      rank true N t.T * penalty β (score true N t v)
      ≤ 2 * (N^2 * penalty β t.g + slack β t v + ε * v^2) := by
  apply (add_le_add (penalty_le h v) (penalty_le k v)).trans
  apply le_of_eq
  rw [rank_formula, pair_matrix, rank_formula, pair_matrix]
  simp only [slack, sign, Bool.false_eq_true, ↓reduceIte]
  ring

end Shift

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → Plane}

public lemma integrable_penalty (hs : MemLp s 2 μ) (β : ℝ) :
    Integrable (fun x => Plane.penalty β (s x)) μ :=
  (((TagLaw.entry 0 0).comp_memLp' hs).integrable_mul
    ((TagLaw.entry 1 1).comp_memLp' hs)).sub
      (((TagLaw.entry 0 1).comp_memLp' hs).integrable_sq.const_mul _)

section Slack

variable {c : ℝ} {f : Ω → Tag} {v : Ω → ℝ}

public lemma memLp_pair (h : TagLaw c μ f) (β : ℝ) :
    MemLp (fun x => Plane.pair β (f x).g (f x).T) 2 μ :=
  (((h.memLp_g_entry 0 0).fun_mul (h.memLp_T_top (fun t => t 0 0))).add
    ((h.memLp_g_entry 1 1).fun_mul (h.memLp_T_top (fun t => t 1 1)))).add
    (((h.memLp_g_entry 0 1).const_mul (2 * β)).fun_mul (h.memLp_T_top (fun t => t 0 1)))

public lemma integrable_det_penalty (h : TagLaw c μ f) (β : ℝ) :
    Integrable (fun x => (f x).T.det * Plane.penalty β (f x).g) μ :=
  (h.memLp_T_top (fun t => t.det)).integrable_mul
    (memLp_one_iff_integrable.mpr (integrable_penalty h.memLg β))

public lemma integrable_slack (h : TagLaw c μ f) (hv : MemLp v 2 μ) (β : ℝ) :
    Integrable (fun x => slack β (f x) (v x)) μ :=
  ((hv.integrable_mul (memLp_pair h β)).sub (integrable_det_penalty h β)).sub hv.integrable_sq

end Slack

namespace Balanced
open Plane

private def K (d : Bool) (β : ℝ) := ‖A d‖ ^ 2 + b ^ 2 * (1 + |β|)

variable {β e : ℝ} {d : Bool}

private lemma bound_sq (X : Plane) :
    ⟪A d, X⟫^2 - b ^ 2 * penalty β X ≤ K d β * ‖X‖ ^ 2 := by
  have h := real_inner_mul_inner_self_le (A d) X
  rw [← pow_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have ha : -(X 0 0 * X 1 1) ≤ ‖X‖ * ‖X‖ := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul (X.norm_apply_le ..) (X.norm_apply_le ..) (abs_nonneg _) (norm_nonneg _)
  have hb : β * X 0 1 ^ 2 ≤ |β| * ‖X‖ ^ 2 :=
    mul_le_mul (le_abs_self β) (sq_le_sq.mpr ((X.norm_apply_le ..).trans (le_abs_self _)))
      (sq_nonneg _) (abs_nonneg _)
  rw [penalty, K]
  linear_combination h + b^2 * (ha + hb)

private lemma bound_simple (h : Balanced d β e μ s) (hs : MemLp s 2 μ)
    (J : SimpleFunc Ω Plane) (hJ : MemLp J 2 μ) :
    b^2 * (e - ∫ x, penalty β (s x) ∂μ) ≤ K d β * ∫ x, ‖s x + J x‖ ^ 2 ∂μ := by
  have h₂ := h.ineq hs J
  have h₃ : MemLp (fun x => s x + J x) 2 μ :=
    -- specify instances early to speed elaboration
    @MemLp.add _ Plane _ _ inferInstance 2 μ s J inferInstance hs hJ
  have ip := integrable_penalty h₃ β
  rw [integral_sub ip (integrable_penalty hs β)] at h₂
  calc
    _ ≤ (∫ x, ⟪A d, s x + J x⟫ ^ 2 ∂μ) - b^2 * ∫ x, penalty β (s x + J x) ∂μ := by
      linear_combination h₂
    _ ≤ _ := by
      have ia := (h₃.const_inner (𝕜 := ℝ) (A d)).integrable_sq
      rw [← integral_const_mul, ← integral_sub ia (ip.const_mul _), ← integral_const_mul]
      exact integral_mono (ia.sub (ip.const_mul _)) (h₃.norm.integrable_sq.const_mul _)
        (fun _ => bound_sq _)

private lemma bound_lp (h : Balanced d β e μ s) (hs : MemLp s 2 μ)
    (j : Lp Plane 2 μ) :
    b^2 * (e - ∫ x, penalty β (s x) ∂μ) ≤ K d β * ‖hs.toLp s + j‖ ^ 2 := by
  refine (Lp.simpleFunc.denseRange (by simp : (2:ℝ≥0∞) ≠ ∞)).induction_on j
    (isClosed_le continuous_const (by fun_prop)) ?_
  intro f
  have he : hs.toLp s + (f : Lp Plane 2 μ) =ᵐ[μ] fun x => s x + Lp.simpleFunc.toSimpleFunc f x := by
    exact (Lp.coeFn_add ..).trans (hs.coeFn_toLp.add (Lp.simpleFunc.toSimpleFunc_eq_toFun f).symm)
  apply (h.bound_simple hs _ (Lp.simpleFunc.memLp f)).trans
  apply le_of_eq
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [real_inner_self_eq_norm_sq, hx]

public lemma le_integral (h : Balanced d β e μ s) (hs : MemLp s 2 μ) :
    e ≤ ∫ x, penalty β (s x) ∂μ := by
  have := h.bound_lp hs (-(hs.toLp s))
  by_contra! hne
  have hp := mul_pos (pow_pos b_pos 2) (sub_pos.mpr hne)
  exact hp.not_ge (by simpa using this)

end Balanced
end OAI.NumberTheory.BSD.C11.G
