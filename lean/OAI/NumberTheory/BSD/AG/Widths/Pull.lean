module

public import OAI.NumberTheory.BSD.AG.Widths.Scale

/-!
# Composition and pullback
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}

variable {r : Bool} {i j : Axis}

/-! ### Products -/

lemma Block.same_color (h : Block A) (e : A i j ≠ 0) : i.color = j.color :=
  Classical.byContradiction fun ne => e (h.cross ne)

lemma Block.real' (h : Block A) (hj : j.color = .E) : (A i j).im = 0 := by
  by_cases hi : i.color = .E
  · exact h.real hi
  · rw [h.cross (fun e => hi (e.trans hj))]
    rfl

lemma Block.star (h : Block A) : Block (star A) where
  cross := by intro i j e; rw [star_apply, h.cross (Ne.symm e), star_zero]
  real := by intro i j ei; simp [h.real' ei]

lemma RatBlock.star (h : RatBlock A) : RatBlock (star A) :=
  ⟨h.toBlock.star, fun i j => star_mem_QI (h.rat j i)⟩

lemma RealMatrix.star (h : RealMatrix A) : RealMatrix (star A) := by
  intro i j
  simp [h j i]

lemma RealMatrix.mul (ha : RealMatrix A) (hb : RealMatrix B) : RealMatrix (A*B) := by
  intro i j
  obtain ⟨_, hs⟩ := A.exists_cols
  rw [hs.mul_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun k _ => by simp [ha i k, hb k j]

lemma AGSubst.tgt_ord (h : AGSubst s t A) (hj : j.isDiv s = false)
    (ne : A i j ≠ 0) : i.isDiv t = false :=
  Bool.eq_false_iff.mpr fun hi => ne (h.lower hi hj)

lemma RealSubst.tgt_ord (h : RealSubst A) (hj : j.div = false)
    (ne : A i j ≠ 0) : i.div = false :=
  Bool.eq_false_iff.mpr fun hi => ne (h.lower hi hj)

private lemma mul_ne (ne : (A * B) i j ≠ 0) : ∃ k, A i k ≠ 0 ∧ B k j ≠ 0 := by
  by_contra! h
  apply ne
  obtain ⟨_, hs⟩ := A.exists_cols
  rw [hs.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : A i k = 0
  · rw [e, zero_mul]
  · rw [h k e, mul_zero]

lemma AGSubst.mul (ha : AGSubst s t A) (hb : AGSubst r s B) :
    AGSubst r t (A * B) where
  toRatBlock := ha.toRatBlock.mul hb.toRatBlock
  lower := by
    intro i j hi hj
    by_contra ne
    obtain ⟨k, h₁, h₂⟩ := mul_ne ne
    exact h₁ (ha.lower hi (hb.tgt_ord hj h₂))
  int := by
    intro i j hj
    obtain ⟨_, hs⟩ := A.exists_cols
    rw [hs.mul_apply]
    refine ZI.sum_mem fun k _ => ?_
    by_cases e : B k j = 0
    · rw [e, mul_zero]
      exact ZI.zero_mem
    · exact ZI.mul_mem (ha.int (hb.tgt_ord hj e)) (hb.int hj)

lemma RealSubst.mul (ha : RealSubst A) (hb : RealSubst B) : RealSubst (A * B) where
  toBlock := ha.toBlock.mul hb.toBlock
  lower := by
    intro i j hi hj
    by_contra ne
    obtain ⟨k, h₁, h₂⟩ := mul_ne ne
    exact h₁ (ha.lower hi (hb.tgt_ord hj h₂))
  ordinary := by
    intro i j j' hj ne e
    by_contra f
    obtain ⟨k, h₁, h₂⟩ := mul_ne e
    obtain ⟨k', h₃, h₄⟩ := mul_ne f
    by_cases same : k = k'
    · subst k'
      exact h₄ (hb.ordinary hj ne h₂)
    · exact h₃ (ha.ordinary (hb.tgt_ord hj h₂) same h₁)

lemma GoodSubst.mul (ha : GoodSubst A) (hb : GoodSubst B) : GoodSubst (A * B) :=
  ⟨ha.toAGSubst.mul hb.toAGSubst, (ha.toRealSubst.mul hb.toRealSubst).ordinary⟩

lemma BlockWidth.star_apply (h : BlockWidth W) (i j : Axis) : star (W i j) = W j i :=
  congrArg (fun M : Width => M j i) h.herm

lemma BlockWidth.diag_im (h : BlockWidth W) (i : Axis) : (W i i).im = 0 :=
  Complex.conj_eq_iff_im.mp (h.star_apply i i)

lemma RealWidth.ordinary' (h : RealWidth W) (hj : j.div = false)
    (ne : i ≠ j) : W i j = 0 := by
  rw [← h.star_apply, h.ordinary hj (Ne.symm ne), star_zero]

lemma GoodWidth.even_all (h : GoodWidth W) (hi : i.div = false) :
    W i j / 2 ∈ ZI := by
  by_cases e : i = j
  · subst j; exact h.even hi
  · rw [h.ordinary hi e, zero_div]
    exact ZI.zero_mem

/-! ### Pullback -/

lemma FMat.Cols.pullW (ha : A.Cols J) : (pullW A W).In J :=
  ⟨ha.adj.mul.mul, ha.mul⟩

lemma FMat.Rows.pullW_apply (ha : A.Rows J) (W : Width) (i j : Axis) :
    pullW A W i j = ∑ k ∈ J, ∑ l ∈ J, Star.star (A k i) * W k l * A l j := by
  have hs : (star A).Cols J := ha.adj
  simp only [pullW, hs.mul_apply, ha.mul_apply, FMat.star_apply,
    Finset.mul_sum, _root_.mul_assoc]

lemma FMat.In.pullW_apply (hw : W.In J) (A : Width) (i j : Axis) :
    pullW A W i j = ∑ k ∈ J, ∑ l ∈ J, Star.star (A k i) * W k l * A l j := by
  have hs : (W * A).Rows J := hw.1.mul
  simp only [pullW, hs.mul_apply, hw.2.mul_apply, FMat.star_apply,
    Finset.mul_sum, _root_.mul_assoc]

lemma FMat.In.pullW_congr (hw : W.In J) (h : ∀ k ∈ J, ∀ i, A k i = B k i) :
    pullW A W = pullW B W := by
  ext1 i j
  rw [hw.pullW_apply, hw.pullW_apply]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
  rw [h k hk, h l hl]

lemma pullW_mul (A B W : Width) :
    pullW (A * B) W = pullW B (pullW A W) := by
  simp only [pullW, star_eq_adj, FMat.adj_mul, FMat.mul_assoc]

lemma pullW_pullW (A B W : Width) :
    pullW B (pullW A W) = pullW (A * B) W := (pullW_mul ..).symm

@[simp] lemma zero_pullW (W : Width) : pullW 0 W = 0 := by simp [pullW]

@[simp] lemma pullW_zero (A : Width) : pullW A 0 = 0 := by simp [pullW]

lemma pullW_add (A W V : Width) : pullW A (W + V) = pullW A W + pullW A V := by
  simp only [pullW, FMat.mul_add, FMat.add_mul]

lemma pullW_neg (A W : Width) : pullW A (-W) = -pullW A W := by simp [pullW]

lemma pullW_sub (A W V : Width) : pullW A (W - V) = pullW A W - pullW A V := by
  rw [sub_eq_add_neg, pullW_add, pullW_neg, sub_eq_add_neg]

lemma pullW_sum {ι : Type*} (A : Width) (u : Finset ι) (f : ι → Width) :
    pullW A (∑ i ∈ u, f i) = ∑ i ∈ u, pullW A (f i) := by
  simp only [pullW, FMat.mul_sum, FMat.sum_mul]

lemma pullW_smul {S : Type*} [Semiring S] [Module S ℂ] [IsScalarTower S ℂ ℂ]
    (A : Width) (z : S) (W : Width) :
    pullW A (z • W) = z • pullW A W := by
  simp [pullW]

def pullWLinear (A : Width) : Width →ₗ[ℝ] Width where
  toFun := pullW A
  map_add' := pullW_add A
  map_smul' := pullW_smul A

lemma star_pullW (A W : Width) : star (pullW A W) = pullW A (star W) := by
  simp only [pullW, star_eq_adj, FMat.adj_mul, FMat.adj_adj, FMat.mul_assoc]

@[simp] lemma neg_pullW (A W : Width) : pullW (-A) W = pullW A W := by simp [pullW]

lemma pullW_parallelogram (A B W : Width) :
    pullW (A+B) W + pullW (A-B) W = 2 • pullW A W + 2 • pullW B W := by
  simp only [sub_eq_add_neg, pullW, star_add, star_neg, FMat.add_mul, FMat.mul_add,
    neg_mul, mul_neg]
  abel

lemma RealMatrix.pullW (hw : RealMatrix W) (ha : RealMatrix A) : RealMatrix (pullW A W) :=
  (ha.star.mul hw).mul ha

lemma RatBlock.pullW (hw : RatBlock W) (ha : RatBlock A) : RatBlock (pullW A W) :=
  (ha.star.mul hw).mul ha

lemma BlockWidth.pullW (hw : BlockWidth W) (ha : Block A) : BlockWidth (pullW A W) where
  toBlock := (ha.star.mul hw.toBlock).mul ha
  herm := by rw [star_pullW, hw.herm]

lemma RealWidth.pullW (hw : RealWidth W) (ha : RealSubst A) : RealWidth (pullW A W) where
  toBlockWidth := hw.toBlockWidth.pullW ha.toBlock
  ordinary := by
    intro i j hi ne
    obtain ⟨_, hs⟩ := A.exists_rows
    rw [hs.pullW_apply]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases e : A k i = 0
    · rw [e, star_zero, zero_mul, zero_mul]
    by_cases same : k = l
    · subst l
      rw [ha.ordinary hi ne e, mul_zero]
    · rw [hw.ordinary (ha.tgt_ord hi e) same, mul_zero, zero_mul]

lemma RawWidth.pullW (hw : RawWidth t W) (ha : AGSubst s t A) :
    RawWidth s (pullW A W) where
  toBlockWidth := hw.toBlockWidth.pullW ha.toBlock
  rat := (hw.toRatBlock.pullW ha.toRatBlock).rat
  int := by
    intro i j hi hj
    obtain ⟨_, hs⟩ := A.exists_rows
    rw [hs.pullW_apply]
    refine ZI.sum_mem fun k _ => ZI.sum_mem fun l _ => ?_
    by_cases e : A k i = 0
    · rw [e, star_zero, zero_mul, zero_mul]; exact ZI.zero_mem
    by_cases f : A l j = 0
    · rw [f, mul_zero]; exact ZI.zero_mem
    exact ZI.mul_mem (ZI.mul_mem (star_mem_ZI (ha.int hi))
      (hw.int (ha.tgt_ord hi e) (ha.tgt_ord hj f))) (ha.int hj)

private lemma even_pullW (ha : AGSubst s t A) (hi : i.isDiv s = false)
    (hj : j.isDiv s = false)
    (h : ∀ k l : Axis, k.isDiv t = false → l.isDiv t = false →
      k.color = i.color → W k l / 2 ∈ ZI) :
    pullW A W i j / 2 ∈ ZI := by
  obtain ⟨_, hs⟩ := A.exists_rows
  simp only [hs.pullW_apply, div_eq_mul_inv, Finset.sum_mul]
  refine ZI.sum_mem fun k _ => ZI.sum_mem fun l _ => ?_
  rw [← div_eq_mul_inv]
  by_cases e : A k i = 0
  · rw [e, star_zero, zero_mul, zero_mul, zero_div]; exact ZI.zero_mem
  by_cases f : A l j = 0
  · rw [f, mul_zero, zero_div]; exact ZI.zero_mem
  rw [mul_div_right_comm, mul_div_assoc]
  exact ZI.mul_mem (ZI.mul_mem (star_mem_ZI (ha.int hi))
    (h k l (ha.tgt_ord hi e) (ha.tgt_ord hj f) (ha.same_color e))) (ha.int hj)

lemma AGWidth.pullW (hw : AGWidth t W) (ha : AGSubst s t A) :
    AGWidth s (pullW A W) where
  toRawWidth := hw.toRawWidth.pullW ha
  evenM := by
    intro i j hi hj ei
    exact even_pullW ha hi hj fun _ _ hk hl ek => hw.evenM hk hl (ek.trans ei)

lemma GoodWidth.pullW (hw : GoodWidth W) (ha : GoodSubst A) :
    GoodWidth (pullW A W) where
  toRealWidth := hw.toRealWidth.pullW ha.toRealSubst
  rat := (hw.toRatBlock.pullW ha.toRatBlock).rat
  even := by
    intro i hi
    exact even_pullW ha.toAGSubst hi hi fun _ _ hk _ _ => hw.even_all hk

lemma RealWidthIn.pullW (hw : RealWidthIn I W) (ha : RealSubst A) (hs : A.Cols J) :
    RealWidthIn J (pullW A W) :=
  ⟨hw.1.pullW ha, hs.pullW⟩

lemma GoodWidthIn.pullW (hw : GoodWidthIn I W) (ha : GoodSubst A) (hs : A.Cols J) :
    GoodWidthIn J (pullW A W) :=
  ⟨hw.1.pullW ha, hs.pullW⟩

lemma BlockWidth.pullW_div (hw : BlockWidth W) (d : AllDiv J)
    (ha : Block A) (hs : A.Cols J) :
    RealWidthIn J (BSD.pullW A W) :=
  ⟨d.realWidth (hw.pullW ha) hs.pullW.1, hs.pullW⟩

lemma RawWidth.pullW_div (hw : RawWidth t W) (d : AllDiv J)
    (ha : RatBlock A) (hs : A.Cols J) :
    GoodWidthIn J (BSD.pullW A W) :=
  ⟨d.goodWidth (hw.toRatBlock.pullW ha)
    (hw.toBlockWidth.pullW ha.toBlock).herm hs.pullW.1, hs.pullW⟩

end OAI.NumberTheory.BSD
