module

public import OAI.NumberTheory.ABC.Effective.Line.DegreeBound
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import OAI.NumberTheory.ABC.Effective.Line.DirectionalLoss

/-!
# Division closure for directional losses

In `Division.specialization` the key condition on the space is closure
under division by L and multiplication by Y. Here we check the
arithmetic for this operation: after pullback the linear factor has
lowest X-weight 0, including after substituting powers. So dividing
doesn't cost directional vanishing order.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Specialize

open ABC.Witt MvPolynomial ABC.Count ABC.Vanishing
variable {K : Type} [Field K]

/-! ## Weight calculus -/

section
variable {σ : Type} {w : σ → ℝ} {B d : ℝ}
variable {g h l : MvPolynomial σ K}

/-- Multiplication by a polynomial with initial weight d increases lowest
weight by at most d. -/
lemma low_factor (hl : Homog w d l) (hne : l ≠ 0) (hh : High w d (h - l))
    (hg : Low w B (h * g)) :
    Low w (B - d) g := by
  intro i hi
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (Finsupp.weight w) ⟨i, hi⟩
  let m := Finsupp.weight w j
  let f := keep (fun k => Finsupp.weight w k = m) g
  have hf : Homog w m f := onSupp_keep _ g
  have hfne : f ≠ 0 := support_nonempty.mp ⟨j, mem_support_keep.mpr ⟨hj, rfl⟩⟩

  have hlf : Low w m g := hmin
  have high : High w m (g - f) := by
    intro k hk
    exact lt_of_le_of_ne (hlf.sub hf.low k hk) (Ne.symm (onSupp_sub_keep _ g k hk))
  apply le_trans _ (hlf i hi)
  rw [sub_le_iff_le_add']
  by_contra! hbound
  have hlhigh : High w (d + m) (l * f) := by
    rw [show l * f = h * g - (h - l) * g - l * (g - f) by ring]
    exact ((hg.high hbound).sub (hh.mul_low hlf)).sub (hl.low.mul_high high)
  exact mul_ne_zero hne hfne (hlhigh.eq_zero (hl.mul hf).deg)

lemma homog_factor (hl : Homog w d l) (hne : l ≠ 0)
    (hg : Homog w B (l * g)) : Homog w (B - d) g := by
  have low := low_factor hl hne (by simp) hg.low
  have neg := low_factor (hl.scaled (-1)) hne (by simp) (hg.scaled (-1)).low
  refine Homog.of ?_ low
  intro k hk
  have le := neg k hk
  simp only [ABC.Witt.weight_smul] at le
  linarith

end

/-! ## The linear factor -/

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

local notation "x" => (X (0,0) : WP (Fin 2) s K)
local notation "y" => (X (1,0) : WP (Fin 2) s K)

omit [Fact p.Prime] in
public lemma homo_step {B : ℝ} {a : K} {g : WP (Fin 2) s K}
    (hg : Homog (wt p) B ((x - C a * y) * g)) :
    Homog (wt p) B (y * g) := by
  have hx : Homog (wt p) 1 x := Homog.X (by simp [wt])
  have hy : Homog (wt p) 1 y := Homog.X (by simp [wt])
  have hne : x - C a * y ≠ 0 := by
    intro eq
    apply_fun aeval (fun i => if i.1 = 0 then (1 : K) else 0) at eq
    simp at eq
  simpa using hy.mul (homog_factor (hx.sub (hy.C_mul a)) hne hg)


variable {a : K} {c : Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}

lemma denominator (e : ℕ) :
    powX p e (pull c (x - C a * y)) =
      C (W.base (c 0 0) - a * W.base (c 1 0)) * x ^ e +
      C (W.base (c 0 1) - a * W.base (c 1 1)) * y := by
  rw [powX, waeval_pull, map_sub, map_mul, waeval_C, waeval_X, waeval_X]
  dsimp only
  rw [← W.base_apply, ← W.base_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
    W.base_map, base_wx, algebraMap_eq, map_sub]
  ring

lemma loss_step_aux {e : ℕ} (he : 0 < e)
    (ha : W.base (c 0 1) - a * W.base (c 1 1) ≠ 0)
    {w : Fin 2 × Fin s → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hx : 0 < w (0, 0)) (hy : w (1, 0) = 0)
    {g : WP (Fin 2) s K} {B : ℝ}
    (hg : Low w B (powX p e (pull c ((x - C a * y) * g)))) :
    Low w B (powX p e (pull c (y * g))) := by
  rw [map_mul, map_mul, denominator] at hg
  have hl : Homog w 0 (C (W.base (c 0 1) - a * W.base (c 1 1)) * y) :=
    (Homog.X hy).C_mul _
  rw [map_mul, map_mul]
  refine Low.mul_left ?_ hw
  rw [← sub_zero B]
  refine low_factor hl (mul_ne_zero (C_ne_zero.mpr ha) (X_ne_zero _)) ?_ hg
  rw [add_sub_cancel_right]
  have hxpow : High w 0 (x ^ e) := by simpa using (High.X (R := K) hx).pow he
  exact hxpow.C_mul _

public lemma loss_step {ι : Type}
    {c : ι → Matrix (Fin 2) (Fin 2) (ABC.Witt.W p s K)}
    (ha : ∀ i, W.base (c i 0 1) - a * W.base (c i 1 1) ≠ 0)
    {g : WP (Fin 2) s K} {ε D L : ℝ}
    (hg : Loss p ε D L c ((x - C a * y) * g)) :
    Loss p ε D L c (y * g) := by
  intro i
  constructor
  · rw [← powX_one (p := p) (pull (c i) _)]
    refine loss_step_aux Nat.one_pos (ha i) xWt_nonneg
      (by simp [xWt, wt]) (by simp [xWt]) ?_
    rw [powX_one]
    exact (hg i).1
  · intro e he hep
    exact loss_step_aux he (ha i) xBase_nonneg (by simp [xBase]) (by simp [xBase])
      ((hg i).2 _ he hep)

end OAI.NumberTheory.ABC.Effective.Line.Specialize
