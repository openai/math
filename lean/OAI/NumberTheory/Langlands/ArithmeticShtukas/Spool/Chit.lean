module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.RegsNeutral
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Ink
public import OAI.NumberTheory.Langlands.Score2.NormalLaw.Doubles
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI

/-! Uniform threshold estimates and lag errors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open ArithmeticIntersections Arith EN

structure Cushion (r ε a : ℝ) : Prop where
  hr : r ≠ 0
  he : 0 < ε
  ha : 0 < a
  left : a ≤ |r|/2
  right : 2*a ≤ ε * (ε * (|r|/2) / 2)

lemma has_cushion {r ε : ℝ} (hr : r ≠ 0) (he : 0 < ε) :
    ∃ a, ∀ r' : ℝ, |r'| = |r| → Cushion r' ε a := by
  refine ⟨min (|r|/2) (ε * (ε * (|r|/2) / 2) / 2), fun r' e =>
    ⟨abs_pos.mp (e.symm ▸ abs_pos.mpr hr), he, by positivity, ?_, ?_⟩⟩
  · rw [e]; exact min_le_left ..
  · rw [e, ← le_div_iff₀' (by norm_num : (0:ℝ)<2)]
    exact min_le_right ..

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
    (G : GLift N) [G.Sound] {A : Lab K} (t : PosReal)
variable {r ε a : ℝ} {x : State N.gen A}

lemma flag_normal : (G.flag t x).NormalLaw := by
  rw [Score2.NormalLaw, G.law_flag, ← G.dist_flag_sq, G.flag_zero]

lemma near_ink [R.NeutralTensor] (hc : Cushion r ε a) (y : State N.gen A)
    (hd : dist y x ≤ ε*(a/2) / √t.val)
    {c : ℝ} (hc₀ : 0 ≤ c) (h : N.height y ≤ c) :
    Economy (X := (G.regs t).onNeutral A) ((G.flag t x).ge r) (4*ε)
      (|r|⁻¹ * (t.val * c)) := by
  have ht := t.property
  have ha := hc.ha
  have e : dist (G.flag t x) (G.flag t y) = dist y x * √t.val := by
    rw [dist_comm, ← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow,
      Real.sq_sqrt ht.le, G.dist_flag_sq, mul_comm]
  apply economy_of_near
  · refine (flag_normal G t).catches (G.flag t y) hc.hr hc.he ha hc.left hc.right ?_
      (v := r) ⟨by linarith, by linarith⟩
    rw [e]
    exact (le_div_iff₀ (by positivity)).mp hd
  · exact level_cost G t y hc.hr hc₀ h

omit [HaveSys] in
private lemma overflow {d T η : ℝ} (ht : 0 < T) (he : 0 < η) :
    d ≤ T * (2*η + η⁻¹ * max 0 (d/T-η)^2) := by
  rw [← div_le_iff₀' ht]
  generalize d/T = z
  apply le_of_mul_le_mul_left _ he
  rw [mul_add, ← mul_assoc η η⁻¹, mul_inv_cancel₀ he.ne']
  nlinarith [sq_nonneg (max 0 (z-η) - η/2), le_max_right 0 (z-η)]

lemma chit (cue : G.CuesAt) (v : R.Place) [v.canSpec.Good]
    (hc : Cushion r ε a) {H T η : ℝ} (ht : 0 < T) (hH : H = a*T) (he : 0 < η)
    (htiny : √t.val * η ≤ ε * a)
    (x y : State N.gen A) :
    let f := v.canSpec.sp 0 H (G.row t A).bdl
    let d := dist (N.sun v (dilate T x)) (N.sun v (dilate T y)) / T
    gap (f ((G.flag t x).ge r)) (f ((G.flag t y).ge r)) ≤
      4*ε * (v.weight * width 0 H) +
      (√t.val * η⁻¹) * (v.weight * (T * max 0 (d-η)^2)) := by
  dsimp only
  have ha := hc.ha
  have hb := hc.he
  have pH : 0 < H := by rw [hH]; positivity
  have w : width 0 H = H := by simp [width,pH.le]
  have pre := v.canSpec.gap_sp_le 0 H (G.row t A).bdl
    ((G.flag t x).ge r) ((G.flag t x).ge (r+a))

  have gap' := cue v t x y r a T 0 H ha ht (by simpa)
  refine (gap_triangle ..).trans ((add_le_add pre ((div_le_iff₀ v.weight_pos).mp gap')).trans ?_)
  have hx : gap ((G.flag t x).ge r) ((G.flag t x).ge (r+a)) ≤ ε := by
    refine (gap_le_rdist ..).trans ((flag_normal G t).cushion hc.hr hc.he hc.left hc.right
      (by linarith) le_rfl (by linarith))
  have vw := v.weight_pos
  rw [w]
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (overflow ht he) (Real.sqrt_nonneg _)) vw.le)).trans ?_
  rw [hH]
  have slack : 0 ≤ ε * a * v.weight * T := by positivity
  linear_combination 2 * v.weight * T * htiny + slack

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
