module

public import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Divided scopes and scalar multiplication
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}

lemma AllDiv.realSubst (d : AllDiv J) (ha : Block A) (hs : A.Cols J) :
    RealSubst A where
  toBlock := ha
  lower := by
    intro i j _ hj
    exact hs (fun e => by simp [d e] at hj)
  ordinary := by
    intro i j k hj _ ne
    exact (ne (hs (fun e => by simp [d e] at hj))).elim

lemma AllDiv.agSubst (d : AllDiv J) (ha : RatBlock A) (hs : A.Cols J) :
    AGSubst true t A where
  toRatBlock := ha
  lower := by
    intro i j _ hj
    exact hs (fun e => by simp [d e] at hj)
  int := by
    intro i j hj
    rw [hs (fun e => by simp [d e] at hj)]
    exact ZI.zero_mem

lemma AllDiv.goodSubst (d : AllDiv J) (ha : RatBlock A) (hs : A.Cols J) : GoodSubst A :=
  ⟨d.agSubst ha hs, (d.realSubst ha.toBlock hs).ordinary⟩

lemma AllDiv.realWidth (d : AllDiv J) (h : BlockWidth W) (hs : W.Rows J) :
    RealWidth W where
  toBlockWidth := h
  ordinary := by
    intro i j hi _
    exact hs (fun e => by simp [d e] at hi)

lemma AllDiv.goodWidth (d : AllDiv J) (h : RatBlock W)
    (he : star W = W) (hs : W.Rows J) :
    GoodWidth W where
  toRealWidth := d.realWidth ⟨h.toBlock, he⟩ hs
  rat := h.rat
  even := by
    intro i hi
    have hj : i ∉ J := fun e => by simp [d e] at hi
    rw [hs hj, zero_div]
    exact ZI.zero_mem

lemma AllDiv.realRow (d : AllDiv J) (h : BlockRow c x) (hs : x.support ⊆ J) :
    RealRow c x where
  toBlockRow := h
  divided := by
    intro i hi
    exact Finsupp.notMem_support_iff.mp (fun e => by simp [d (hs e)] at hi)

lemma AllDiv.goodRow (d : AllDiv J) (h : RatRow c x) (hs : x.support ⊆ J) :
    GoodRow c x :=
  ⟨d.realRow h.toBlockRow hs, h.rat⟩

lemma Uniform.cross (u : Uniform J c) (hs : A.In J) {i j : Axis}
    (ne : i.color ≠ j.color) :
    A i j = 0 := by
  by_cases hi : i ∈ J
  · exact hs.2 (fun e => ne ((u.1 hi).trans (u.1 e).symm))
  · exact hs.1 hi

lemma Uniform.block (u : Uniform J c) (hs : A.In J) (hr : c = .E → RealMatrix A) :
    Block A where
  cross := fun _ _ => u.cross hs
  real := by
    intro i j ei
    by_cases hi : i ∈ J
    · exact hr ((u.1 hi).symm.trans ei) _ _
    · rw [hs.1 hi]; rfl

lemma Uniform.realMatrix (u : Uniform J .E) (hs : A.Rows J) (h : Block A) :
    RealMatrix A := by
  intro i j
  by_cases hi : i ∈ J
  · exact h.real (u.1 hi)
  · rw [hs hi]; rfl

lemma Uniform.realRow (u : Uniform J c) (hs : x.support ⊆ J)
    (hr : c = .E → ∀ i, (x i).im = 0) :
    RealRow c x :=
  u.2.realRow
    ⟨fun _ ne => Finsupp.notMem_support_iff.mp (fun e => ne (u.1 (hs e))), hr⟩ hs

lemma BlockRow.eq_zero_of_uniform (h : BlockRow c x) {c' : Color}
    (hs : x.support ⊆ J) (u : Uniform J c') (ne : c ≠ c') :
    x = 0 := by
  ext1 i
  by_cases hi : i ∈ J
  · exact h.cross (fun e => ne (e.symm.trans (u.1 hi)))
  · exact Finsupp.notMem_support_iff.mp (fun e => hi (hs e))

lemma GoodRowIn.color (h : GoodRowIn J c x) {c' : Color} (u : Uniform J c') :
    GoodRowIn J c' x := by
  by_cases e : c = c'
  · exact e ▸ h
  rw [h.1.eq_zero_of_uniform h.2 u e]
  exact .zero

lemma RealRowIn.color (h : RealRowIn J c x) {c' : Color} (u : Uniform J c') :
    RealRowIn J c' x := by
  by_cases e : c = c'
  · exact e ▸ h
  rw [h.1.eq_zero_of_uniform h.2 u e]
  exact .zero

/-! ### Real scaling -/

lemma RealMatrix.smul (h : RealMatrix A) (r : ℝ) : RealMatrix (r • A) := by
  intro i j
  simp [h i j]

lemma Block.smul (h : Block A) (r : ℝ) : Block (r • A) where
  cross := fun _ _ e => by rw [FMat.smul_apply, h.cross e, smul_zero]
  real := fun _ _ e => by simp [h.real e]

lemma BlockWidth.smul (h : BlockWidth W) (r : ℝ) : BlockWidth (r • W) where
  toBlock := h.toBlock.smul r
  herm := by rw [star_smul, star_trivial, h.herm]

lemma RealWidth.smul (h : RealWidth W) (r : ℝ) : RealWidth (r • W) where
  toBlockWidth := h.toBlockWidth.smul r
  ordinary := fun _ _ hi ne => by rw [FMat.smul_apply, h.ordinary hi ne, smul_zero]

lemma RealWidthIn.smul (h : RealWidthIn J W) (r : ℝ) : RealWidthIn J (r • W) :=
  ⟨h.1.smul r, h.2.smul r⟩

lemma RealSubst.zero : RealSubst 0 := ⟨.zero, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

lemma RealSubst.smul (h : RealSubst A) (r : ℝ) : RealSubst (r • A) where
  toBlock := h.toBlock.smul r
  lower := fun _ _ hi hj => by rw [FMat.smul_apply, h.lower hi hj, smul_zero]
  ordinary := by
    intro i j k hj ne hne
    have e : A i j ≠ 0 := fun hz => hne (by rw [FMat.smul_apply, hz, smul_zero])
    rw [FMat.smul_apply, h.ordinary hj ne e, smul_zero]

lemma RealSubst.neg (h : RealSubst A) : RealSubst (-A) := by
  simpa only [neg_one_smul ℝ A] using h.smul (-1)

lemma RealSubst.nsmul (h : RealSubst A) (n : ℕ) : RealSubst (n • A) := by
  simpa only [Nat.cast_smul_eq_nsmul ℝ n A] using h.smul n

lemma RealSubst.zsmul (h : RealSubst A) (n : ℤ) : RealSubst (n • A) := by
  simpa only [Int.cast_smul_eq_zsmul ℝ n A] using h.smul n

lemma BlockRow.smul (h : BlockRow c x) (r : ℝ) : BlockRow c (r • x) where
  cross := fun _ ne => by rw [Finsupp.smul_apply, h.cross ne, smul_zero]
  real e i := by simp [h.real e]

lemma RealRow.smul (h : RealRow c x) (r : ℝ) : RealRow c (r • x) where
  toBlockRow := h.toBlockRow.smul r
  divided := fun _ hi => by rw [Finsupp.smul_apply, h.divided hi, smul_zero]

lemma RealRowIn.smul (h : RealRowIn J c x) (r : ℝ) : RealRowIn J c (r • x) :=
  ⟨h.1.smul r, Finsupp.support_smul.trans h.2⟩

/-! ### Rational scaling -/

lemma RealMatrix.qsmul (h : RealMatrix A) (q : ℚ) : RealMatrix (q • A) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma Block.qsmul (h : Block A) (q : ℚ) : Block (q • A) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma BlockWidth.qsmul (h : BlockWidth A) (q : ℚ) : BlockWidth (q • A) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma RealWidth.qsmul (h : RealWidth A) (q : ℚ) : RealWidth (q • A) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma RealWidthIn.qsmul (h : RealWidthIn J A) (q : ℚ) : RealWidthIn J (q • A) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma RealSubst.qsmul (h : RealSubst A) (q : ℚ) : RealSubst (q • A) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma BlockRow.qsmul (h : BlockRow c x) (q : ℚ) : BlockRow c (q • x) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma RealRow.qsmul (h : RealRow c x) (q : ℚ) : RealRow c (q • x) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma RealRowIn.qsmul (h : RealRowIn J c x) (q : ℚ) : RealRowIn J c (q • x) := by
  simpa only [Rat.cast_smul_eq_qsmul] using h.smul q

lemma RatBlock.qsmul (h : RatBlock A) (q : ℚ) : RatBlock (q • A) where
  toBlock := h.toBlock.qsmul q
  rat i j := by
    rw [FMat.smul_apply, Rat.smul_def]
    exact QI.mul_mem (ratCast_mem_QI q) (h.rat i j)

lemma GoodWidth.qsmul (h : GoodWidth W) (hs : W.In J) (d : AllDiv J) (q : ℚ) :
    GoodWidth (q • W) :=
  d.goodWidth (h.toRatBlock.qsmul q) (h.toRealWidth.qsmul q).herm (hs.smul q).1

lemma GoodWidthIn.qsmul (h : GoodWidthIn J W) (d : AllDiv J) (q : ℚ) :
    GoodWidthIn J (q • W) :=
  ⟨h.1.qsmul h.2 d q, h.2.smul q⟩

lemma GoodSubst.zero : GoodSubst 0 := ⟨.zero, RealSubst.zero.ordinary⟩

lemma GoodSubst.neg (h : GoodSubst A) : GoodSubst (-A) :=
  ⟨h.toAGSubst.neg, h.toRealSubst.neg.ordinary⟩

lemma GoodSubst.nsmul (h : GoodSubst A) (n : ℕ) : GoodSubst (n • A) :=
  ⟨h.toAGSubst.nsmul n, (h.toRealSubst.nsmul n).ordinary⟩

lemma GoodSubst.zsmul (h : GoodSubst A) (n : ℤ) : GoodSubst (n • A) :=
  ⟨h.toAGSubst.zsmul n, (h.toRealSubst.zsmul n).ordinary⟩

lemma GoodSubst.qsmul (h : GoodSubst A) (hs : A.Cols J) (d : AllDiv J) (q : ℚ) :
    GoodSubst (q • A) :=
  d.goodSubst (h.toRatBlock.qsmul q) (hs.smul q)

lemma RatRow.qsmul (h : RatRow c x) (q : ℚ) : RatRow c (q • x) where
  toBlockRow := h.toBlockRow.qsmul q
  rat i := by
    rw [Finsupp.smul_apply, Rat.smul_def]
    exact QI.mul_mem (ratCast_mem_QI q) (h.rat i)

lemma GoodRow.qsmul (h : GoodRow c x) (q : ℚ) : GoodRow c (q • x) :=
  ⟨h.toRealRow.qsmul q, (h.toRatRow.qsmul q).rat⟩

lemma GoodRowIn.qsmul (h : GoodRowIn J c x) (q : ℚ) : GoodRowIn J c (q • x) :=
  ⟨h.1.qsmul q, Finsupp.support_smul.trans h.2⟩

/-! ### Complex scaling -/

variable {z : ℂ}

lemma BlockRow.csmul (h : BlockRow c x) (he : c = .E → z.im = 0) :
    BlockRow c (z • x) where
  cross := fun _ ne => by rw [Finsupp.smul_apply, h.cross ne, smul_zero]
  real e i := by simp [he e, h.real e]

lemma RealRow.csmul (h : RealRow c x) (he : c = .E → z.im = 0) :
    RealRow c (z • x) where
  toBlockRow := h.toBlockRow.csmul he
  divided := fun _ hi => by rw [Finsupp.smul_apply, h.divided hi, smul_zero]

lemma RealRowIn.csmul (h : RealRowIn J c x) (he : c = .E → z.im = 0) :
    RealRowIn J c (z • x) :=
  ⟨h.1.csmul he, Finsupp.support_smul.trans h.2⟩

lemma RatRow.csmul (h : RatRow c x) (hz : z ∈ QI) (he : c = .E → z.im = 0) :
    RatRow c (z • x) :=
  ⟨h.toBlockRow.csmul he, fun i => QI.mul_mem hz (h.rat i)⟩

lemma GoodRow.csmul (h : GoodRow c x) (hz : z ∈ QI) (he : c = .E → z.im = 0) :
    GoodRow c (z • x) :=
  ⟨h.toRealRow.csmul he, fun i => QI.mul_mem hz (h.rat i)⟩

lemma GoodRowIn.csmul (h : GoodRowIn J c x) (hz : z ∈ QI) (he : c = .E → z.im = 0) :
    GoodRowIn J c (z • x) :=
  ⟨h.1.csmul hz he, Finsupp.support_smul.trans h.2⟩

lemma AGRow.csmul (h : AGRow t c x) (hz : z ∈ ZI) (he : c = .E → z.im = 0) :
    AGRow t c (z • x) :=
  ⟨h.toBlockRow.csmul he,
   fun i => QI.mul_mem (zi_le_qi hz) (h.rat i),
   fun _ hi => ZI.mul_mem hz (h.int hi)⟩

lemma BlockRow.I_smul (h : BlockRow .M x) : BlockRow .M (Complex.I • x) :=
  h.csmul (by simp)

lemma RealRow.I_smul (h : RealRow .M x) : RealRow .M (Complex.I • x) :=
  h.csmul (by simp)

lemma RealRowIn.I_smul (h : RealRowIn J .M x) : RealRowIn J .M (Complex.I • x) :=
  h.csmul (by simp)

lemma RatRow.I_smul (h : RatRow .M x) : RatRow .M (Complex.I • x) :=
  h.csmul I_mem_QI (by simp)

lemma GoodRow.I_smul (h : GoodRow .M x) : GoodRow .M (Complex.I • x) :=
  h.csmul I_mem_QI (by simp)

lemma GoodRowIn.I_smul (h : GoodRowIn J .M x) : GoodRowIn J .M (Complex.I • x) :=
  h.csmul I_mem_QI (by simp)

lemma AGRow.I_smul (h : AGRow t .M x) : AGRow t .M (Complex.I • x) :=
  h.csmul I_mem_ZI (by simp)

end OAI.NumberTheory.BSD
