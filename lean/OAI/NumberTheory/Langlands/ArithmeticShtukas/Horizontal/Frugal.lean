module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.Threshold
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! Visibility and cheapness. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal

open ArithmeticIntersections Arith EN ProbabilityTheory Filter

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
    (G : GLift N) [G.Sound] (t : PosReal) {A : Lab K} {a : ℝ}

theorem uniform_ge (ha : a ≠ 0) :
    UniformContinuous (fun x : State N.gen A => (G.flag t x).ge a) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  have ht := Real.sqrt_pos.mpr t.prop
  refine ⟨stepBound a (ε/2) / √t.val, div_pos (stepBound_pos ha (half_pos he)) ht, ?_⟩
  intro x y h
  rw [dist_eq_rdist]
  refine (threshold (G.law_flag t x) (G.law_flag t y) ha (half_pos he) ?_).trans_lt
    (half_lt_self he)
  rw [← Real.sqrt_sq dist_nonneg, G.dist_flag_sq, Real.sqrt_mul t.prop.le,
    Real.sqrt_sq dist_nonneg]
  exact ((lt_div_iff₀' ht).mp h).le

theorem inexpensive (ha : a ≠ 0) {x : State N.gen A} {c : ℝ}
    (hc : 0 ≤ c) (hx : N.height x ≤ ↑c) :
    -(G.row t A).bdl.d ((G.flag t x).ge a) ≤ ↑((t.val / |a| * c : ℝ)) := by
  have ht := t.prop
  by_cases hz : x = 0
  · subst x
    suffices h : (G.row t A).bdl.d ((G.flag t (0 : State N.gen A)).ge a) = 0 by
      rw [h, neg_zero, EReal.coe_nonneg]
      positivity
    rw [G.flag_zero, Score2.toScore_zero, Score.zero_def, Score.ge_constant]
    split <;> simp [(G.neutral t A).deg]
  rw [G.level t x hz]
  rw [show t.val / |a| * c = (1 / |a|) * (t.val * c) by ring, EReal.coe_mul, EReal.coe_mul]

  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (EReal.coe_nonneg.mpr ht.le)) (EReal.coe_nonneg.mpr (gaussianPDFReal_nonneg ..))) ?_
  rw [← EReal.coe_mul]
  exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr (density_le _ ha))
    (EReal.coe_nonneg.mpr (by positivity))

theorem cheap_ge (ha : a ≠ 0) {x : ℝ → State N.gen A}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ u in atTop, ∃ y, dist (x u) y ≤ ε ∧ N.height y ≤ ↑ε) :
    (G.row t A).bdl.Cheap (fun u => (G.flag t (x u)).ge a) := by
  intro ε he
  have ht := div_pos t.prop (abs_pos.mpr ha)
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp (uniform_ge (A := A) G t ha) ε he
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min hd (div_pos he ht))
  filter_upwards [h c hc] with u hu
  obtain ⟨y, hy, hy'⟩ := hu
  rw [zero_sub, EReal.coe_neg]
  refine ⟨(G.flag t y).ge a, (hδ (hy.trans_lt (lt_min_iff.mp hc').1)).le, ?_⟩
  rw [EReal.neg_le]
  exact (inexpensive G t ha hc.le hy').trans
    (EReal.coe_le_coe_iff.mpr ((lt_div_iff₀' ht).mp (lt_min_iff.mp hc').2).le)

theorem visible_ge (ha : a ≠ 0) (x : State N.gen A) :
    (G.row t A).bdl.Visible ((G.flag t x).ge a) := by
  have := G.blue
  have h := mem_closure_image (uniform_ge G t ha).continuous.continuousAt
    (Sky.Good.dense_finite _ x)
  refine closure_mono ?_ h
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, h, -⟩ := EReal.exists_between_coe_real hy
  have hg := inexpensive G t ha (le_max_right c 0)
    (h.le.trans (EReal.coe_le_coe_iff.mpr (le_max_left c 0)))
  rw [← EReal.neg_le, ← EReal.coe_neg] at hg
  exact Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le hg).ne'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal
