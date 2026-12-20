module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law

/-!
# Soft expansion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (soft logBot expBot scaleBot)
open Filter Topology
open scoped Classical

namespace Gibbs

variable {I : Type} [Fintype I] {w : ℝ}

/-- Probability vector. -/
structure Prob (q : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ q i
  sum : ∑ i, q i = 1

variable {q : I → ℝ}

/-- Weighted soft-max. -/
def mix (w : ℝ) (q x : I → ℝ) :=
  w * Real.log (∑ i, q i * Real.exp (x i / w))

/-- Bid to encode a probability under soft-max. -/
def bias (w : ℝ) (p : ℝ) : WithBot ℝ :=
  if p = 0 then ⊥ else ↑(w * Real.log p)

namespace Prob
variable (h : Prob q)
include h

lemma jensen (x : I → ℝ) : Real.exp (∑ i, q i * x i) ≤ ∑ i, q i * Real.exp (x i) :=
  convexOn_exp.map_sum_le (fun i _ => h.nn i) h.sum (fun _ _ => Set.mem_univ _)

lemma pos (x : I → ℝ) : 0 < ∑ i, q i * Real.exp (x i) :=
  (Real.exp_pos _).trans_le (h.jensen x)

lemma lower (hw : 0 < w) (x : I → ℝ) : ∑ i, q i * x i ≤ mix w q x := by
  rw [mix, mul_comm, ← div_le_iff₀ hw, Real.le_log_iff_exp_le (h.pos _), Finset.sum_div]
  simpa only [← mul_div_assoc] using h.jensen (fun i => x i / w)

lemma soft_bias (hw : 0 < w) (x : I → ℝ) :
    soft w (fun i => bias w (q i) + ↑(x i)) = ↑(mix w q x) := by
  have e (i) : expBot (scaleBot w⁻¹ (bias w (q i) + ↑(x i))) = q i * Real.exp (x i / w) := by
    rcases (h.nn i).eq_or_lt with hh | hh
    · simp [← hh, bias]
    rw [bias, ite_eq_right hh.ne', ← WithBot.coe_add, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe,
      mul_add, inv_mul_cancel_left₀ hw.ne', Real.exp_add, Real.exp_log hh, div_eq_inv_mul]
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft, ite_eq_right hw.ne']
  simp_rw [e]
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.logBot, ite_eq_right (h.pos _).ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]; rfl

lemma limit (x : I → ℝ) : Tendsto (fun w => mix w q x) atTop (𝓝 (∑ i, q i * x i)) := by
  let f (z : ℝ) := ∑ i, q i * Real.exp (x i * z)
  have hf : HasDerivAt f (∑ i, q i * x i) 0 := by
    unfold f
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (x i)).exp.const_mul (q i))
  have e : f 0 = 1 := by simp [f, h.sum]
  have t := (hf.log (by rw [e]; simp)).tendsto_slope.comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE _))
  rw [e, div_one] at t
  refine t.congr fun w => ?_
  rw [Function.comp_apply, slope_def_field]
  simp only [e, Real.log_one, sub_zero, div_inv_eq_mul]
  rw [mul_comm]
  simp [mix, f, div_eq_mul_inv]

lemma mono_add (hw : 0 < w) {x y : I → ℝ} {c : ℝ} (e : ∀ i, x i ≤ y i + c) :
    mix w q x ≤ mix w q y + c := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, ← h.soft_bias hw, ← h.soft_bias hw,
    ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw.le
  intro i
  rw [add_assoc, ← WithBot.coe_add]
  exact add_le_add_right (WithBot.coe_le_coe.mpr (e i)) _

lemma expansion {w : ℝ → ℝ} (hw : Tendsto w atTop atTop)
    {x : ℝ → I → ℝ} {y : I → ℝ} (hx : ∀ i, Tendsto (fun J => x J i) atTop (𝓝 (y i))) :
    Tendsto (fun J => mix (w J) q (x J)) atTop (𝓝 (∑ i, q i * y i)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_finsetSum _ fun i _ => (hx i).const_mul _)
    _ (by filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J hJ; exact h.lower hJ _)
    (show ∀ᶠ J in atTop, _ ≤ mix (w J) q y + ∑ i, |x J i - y i| from ?_)
  · have t := ((h.limit y).comp hw).add
      (tendsto_finsetSum Finset.univ fun i _ => ((hx i).sub_const (y i)).abs)
    simpa only [Function.comp_def, sub_self, abs_zero, Finset.sum_const_zero, add_zero] using t
  · filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J hJ
    apply h.mono_add hJ
    intro i
    rw [← sub_le_iff_le_add']
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |x J i - y i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _))

end Prob

/-- Uniform weights. -/
def uniform (I : Type) : I → ℝ := fun _ => (Nat.card I : ℝ)⁻¹

lemma prob_uniform [Nonempty I] : Prob (uniform I) := by
  constructor
  · intro; unfold uniform; positivity
  · simp [uniform, Nat.card_eq_fintype_card, Fintype.card_ne_zero]

lemma soft_uniform [Nonempty I] (hw : 0 < w) (x : I → ℝ) :
    soft w (fun i => ↑(x i)) = ↑(mix w (uniform I) x + w * Real.log (Nat.card I)) := by
  rw [WithBot.coe_add, ← prob_uniform.soft_bias hw, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  congr 1; ext i
  rw [bias, uniform, ite_eq_right (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')),
    ← WithBot.coe_add, ← WithBot.coe_add, Real.log_inv]
  congr 1; ring

lemma soft_real [Nonempty I] (hw : 0 < w) (x : I → ℝ) :
    soft w (fun i => ↑(x i)) = ↑(w * Real.log (∑ i, Real.exp (x i / w))) := by
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft, ite_eq_right hw.ne']
  simp only [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, div_eq_inv_mul]
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.logBot, ite_eq_right (by positivity), OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

namespace Prob

variable (h : Prob q)
include h

lemma unit (i) : q i ≤ 1 :=
  h.sum ▸ Finset.single_le_sum (fun j _ => h.nn j) (Finset.mem_univ i)

lemma nonempty : Nonempty I := by
  by_contra! n
  simpa using h.sum

lemma gibbs (hw : 0 < w) (x : I → ℝ) (f : I → WithBot ℝ)
    (hf : ∀ i, q i ≠ 0 → ↑(x i) ≤ f i) :
    ↑(∑ i, q i * (x i - w * Real.log (q i))) ≤ soft w f := by
  refine (WithBot.coe_le_coe.mpr (h.lower hw _)).trans ?_
  rw [← h.soft_bias hw]
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw.le
  intro i
  by_cases z : q i = 0
  · simp [bias, z]
  rw [bias, ite_eq_right z, ← WithBot.coe_add, add_sub_cancel]
  exact hf i z

end Prob

/-- Entropy of a probability vector. -/
def entropy (q : I → ℝ) := ∑ i, q i * (-Real.log (q i))

lemma Prob.entropy_nn (h : Prob q) : 0 ≤ entropy q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.nn i)
    (neg_nonneg.mpr (Real.log_nonpos (h.nn i) (h.unit i)))

lemma Prob.entropy_le (h : Prob q) : entropy q ≤ Real.log (Nat.card I) := by
  have := h.nonempty
  simpa [entropy, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card] using
    h.gibbs zero_lt_one (fun _ => 0) (fun _ => 0) (by simp)

end Gibbs

end OAI.NumberTheory.HeckeWeil.T
