module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Height gives cut cost even for small variance. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
open ProbabilityTheory Real

lemma density_le {s : ℝ} (h : s ≠ 0) (v : NNReal) :
    gaussianPDFReal 0 v s ≤ |s|⁻¹ := by
  rw [gaussianPDFReal, sub_zero]
  rcases eq_or_ne (v : ℝ) 0 with e|e
  · simp [e]
  have p : 0 < (v : ℝ) := lt_of_le_of_ne v.coe_nonneg (Ne.symm e)
  rw [neg_div, Real.exp_neg, ← mul_inv]
  apply inv_anti₀ (by positivity)
  rw [← sq_le_sq₀ (by positivity) (by positivity), sq_abs, mul_pow, Real.sq_sqrt (by positivity),
    ← Real.exp_nat_mul]
  have he := Real.add_one_le_exp (2 * (s^2 / (2*(v : ℝ))))
  norm_num
  calc s^2
    _ = (v : ℝ) * (2 * (s^2 / (2*(v : ℝ)))) := by field_simp
    _ ≤ _ := mul_le_mul (by nlinarith [two_le_pi]) (by linarith) (by positivity) (by positivity)


open ArithmeticIntersections Arith EN
variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
    (G : GLift N) [G.Sound] {A : Lab K} (t : PosReal)

lemma level_cost (y : State N.gen A) {c s : ℝ} (hs : s ≠ 0) (hc : 0 ≤ c)
    (h : N.height y ≤ c) :
    -(G.row t A).bdl.d ((G.flag t y).ge s) ≤ (↑(|s|⁻¹ * (t.val * c) : ℝ) : EReal) := by
  have ht := t.property
  by_cases hy : y = 0
  · subst y
    rw [G.flag_zero]
    have z : (G.row t A).bdl.deg = 0 := (G.neutral t A).deg
    change -(G.row t A).bdl.d (if s ≤ 0 then ⊤ else ⊥) ≤ _
    split <;> simp [z] <;> positivity
  rw [G.level t y hy, EReal.coe_mul, EReal.coe_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (EReal.coe_nonneg.mpr (gaussianPDFReal_nonneg ..))) ?_
  exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr (density_le hs _)) (by positivity)

omit [HaveSys] [Coherent R] in
lemma economy_of_near [R.NeutralTensor] {X : R.N}
    {x y : R.wires.pred X} {ε c : ℝ}
    (h : rdist x y ≤ ε) (hy : -(R.ofN X).d y ≤ c) :
    Economy x ε c := by
  have hn : (R.ofN X).d y ≠ ⊥ := by intro hb; simp [hb] at hy
  refine ⟨_,Bundle.d_ne_bot.mp hn, h, ?_⟩
  rwa [← EReal.coe_le_coe_iff, EReal.coe_neg, EReal.coe_toReal (Bundle.d_ne_top _ _) hn]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
