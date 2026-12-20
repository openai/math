module

public import OAI.NumberTheory.BSD.AG.Widths.IntegralDiag

/-!
# A negative direction on a fresh divided axis
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

lemma pullW_rowAt (i : Axis) (x : MarkRow) (W : Width) :
    pullW (rowAt i x) W = W i i • outer x := by
  ext1 j k
  rw [pullW, mul_rowAt_apply, ← star_star (star (rowAt i x) * W), star_apply,
      star_mul, star_star, mul_rowAt_apply, star_apply, star_mul, star_star,
      FMat.smul_apply, smul_eq_mul, outer_apply]
  ring

lemma RatBlock.negative_dir (hr : RatBlock W) (hw : Star.star W = W)
    (hs : W.In J) (hn : ¬ 0 ≤ W) :
    ∃ i ∉ J, i.div = true ∧ ∃ A : Width, A.Cols {i} ∧ RatBlock A ∧
      ∃ n : ℕ, 0 < n ∧ BSD.pullW A W = -(n • i.sq) := by
  obtain ⟨A, B, m, p⟩ := WidthElim.cleared hr hw hs
  rw [← p.diag_nonneg_iff hs, not_forall] at hn
  obtain ⟨j, h⟩ := hn
  obtain ⟨-, hj⟩ := Classical.not_imp.mp h
  let z := BSD.pullW A W j j
  have hi : z.im = 0 := p.raw.diag_im j
  have hz : z.re < 0 := lt_of_not_ge fun h => hj (Complex.nonneg_iff.mpr ⟨h, hi.symm⟩)
  have e : 0 ≤ -z := Complex.nonneg_iff.mpr ⟨by simpa using hz.le, by simp [hi]⟩
  obtain ⟨n, en⟩ := nonneg_mem_ZI (ZI.neg_mem (p.raw.int rfl rfl)) e
  have ez : BSD.pullW A W j j = -(n : ℂ) := neg_eq_iff_eq_neg.mp en
  have pos : 0 < n := Nat.pos_of_ne_zero fun h => hj (by simp [ez, h])
  obtain ⟨i, out, c, d⟩ := exists_fresh_axis j.color true J
  refine ⟨i, out, d, A * rowAt j i.row, Cols.mul (.rowAt (by simp)),
    p.ag.toRatBlock.mul ((i.goodRow d).rowAt c.symm).toRatBlock, n, pos, ?_⟩
  rw [pullW_mul, pullW_rowAt, ez, neg_smul, Nat.cast_smul_eq_nsmul]

lemma SimpleCols.add_div (ha : SimpleCols true A) (d : AllDiv J) (hb : B.Cols J) :
    SimpleCols true (A + B) where
  single := by
    intro j hj hm i k ne
    have out : j ∉ J := fun e => by simp [d e] at hj
    simpa [hb out] using ha.single hj hm ne
  pure := by
    intro j hj hm i
    have out : j ∉ J := fun e => by simp [d e] at hj
    simpa [hb out] using ha.pure hj hm i

lemma RawWidth.nonpsd (hw : RawWidth true W) (h : W.In J) (hn : ¬ 0 ≤ W) :
    ∃ i ∉ J, i.div = true ∧ ∃ A B,
      AGSubst true true A ∧ AGSubst true true B ∧ SimpleCols true A ∧ SimpleCols true B ∧
      A * projW J = projW J ∧ B * projW J = projW J ∧
      ∃ n : ℕ, 0 < n ∧ BSD.pullW A W + BSD.pullW B W = (W+W) + -(n • i.sq) := by
  obtain ⟨i, hi, di, A, hs, ha, n, pn, e⟩ := hw.negative_dir hw.herm h hn
  have zero : A * projW J = 0 := by
    ext1 j k
    rw [mul_proj_apply, FMat.zero_apply]
    split
    · rename_i hk
      exact hs (fun he => hi (Finset.mem_singleton.mp he ▸ hk))
    · rfl
  have d : AllDiv {i} := by simpa [AllDiv]
  have g := (d.goodSubst ha hs).toAGSubst
  refine ⟨i, hi, di, projW J + A, projW J - A, .add .proj g, .sub .proj g, .add_div .proj d hs,
    ?_, ?_, ?_, 2*n, Nat.mul_pos (by decide) pn, ?_⟩
  · rw [sub_eq_add_neg]
    exact .add_div .proj d hs.neg
  · rw [add_mul, zero, add_zero, In.proj.2.mul_proj]
  · rw [sub_mul, zero, sub_zero, In.proj.2.mul_proj]
  · rw [pullW_parallelogram, h.pullW_proj, _root_.two_smul, e, smul_neg, smul_smul]

end OAI.NumberTheory.BSD
