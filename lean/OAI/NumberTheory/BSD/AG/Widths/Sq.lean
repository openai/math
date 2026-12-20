module

public import OAI.NumberTheory.BSD.AG.Widths.Basic

/-!
# Square widths and the unit width of a mark
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

/-- Unit width of the mark. -/
abbrev Axis.sq (i : Axis) : Width := outer i.row

variable {i : Axis} {J : Scope} {t : Bool} {c : Color} {x y : MarkRow}

structure RatRow (c : Color) (x : MarkRow) : Prop extends BlockRow c x where
  rat : ∀ i, x i ∈ QI

lemma AGRow.toRatRow (h : AGRow t c x) : RatRow c x := ⟨h.toBlockRow, h.rat⟩

lemma GoodRow.toRatRow (h : GoodRow c x) : RatRow c x := ⟨h.toBlockRow, h.rat⟩

lemma BlockRow.outer (h : BlockRow c x) : BlockWidth (outer x) where
  herm := adj_outer _
  cross := by
    intro i j e
    rw [outer_apply]
    by_cases ei : i.color = c
    · rw [h.cross (i := j) (fun ej => e (ei.trans ej.symm)), mul_zero]
    · rw [h.cross ei, star_zero, zero_mul]
  real := by
    intro i j ei
    rw [outer_apply]
    by_cases ec : c = .E
    · simp [h.real ec]
    · rw [h.cross (fun e => ec (e.symm.trans ei)), star_zero, zero_mul]
      rfl

lemma RealRow.outer (h : RealRow c x) : RealWidth (outer x) where
  toBlockWidth := h.toBlockRow.outer
  ordinary := by
    intro i j hi _
    rw [outer_apply, h.divided hi, star_zero, zero_mul]

lemma RealRowIn.outer (h : RealRowIn J c x) : RealWidthIn J (outer x) :=
  ⟨h.1.outer, .outer h.2⟩

lemma AGRow.outer (h : AGRow t c x) : RawWidth t (outer x) where
  toBlockWidth := h.toBlockRow.outer
  rat i j := by
    rw [outer_apply]
    exact QI.mul_mem (star_mem_QI (h.rat i)) (h.rat j)
  int := by
    intro i j hi hj
    rw [outer_apply]
    exact ZI.mul_mem (star_mem_ZI (h.int hi)) (h.int hj)

lemma AGRow.outer_E (h : AGRow t .E x) : AGWidth t (FMat.outer x) where
  toRawWidth := h.outer
  evenM := by
    intro i j _ _ ei
    have ne : i.color ≠ .E := by simp [ei]
    rw [outer_apply, h.cross ne, star_zero, zero_mul, zero_div]
    exact ZI.zero_mem

lemma GoodRow.outer (h : GoodRow c x) : GoodWidth (outer x) where
  toRealWidth := h.toRealRow.outer
  rat := h.toAGRow.outer.rat
  even := by
    intro i hi
    rw [outer_apply, h.divided hi, mul_zero, zero_div]
    exact ZI.zero_mem

lemma GoodRowIn.outer (h : GoodRowIn J c x) : GoodWidthIn J (outer x) :=
  ⟨h.1.outer, .outer h.2⟩

namespace Axis

lemma row_apply (i j : Axis) : i.row j = if j = i then 1 else 0 := by
  simp only [row, Finsupp.single_apply, eq_comm (a := i)]

@[simp] lemma row_self (i : Axis) : i.row i = 1 := by rw [row_apply, ite_eq_left rfl]

@[simp] lemma support_row (i : Axis) : i.row.support = {i} :=
  Finsupp.support_single _ one_ne_zero

lemma support_row_subset (hi : i ∈ J) : i.row.support ⊆ J := by
  simpa only [support_row, Finset.singleton_subset_iff]

lemma blockRow (i : Axis) : BlockRow i.color i.row where
  cross := by
    intro j ne
    rw [row_apply, ite_eq_right (fun e => ne (congrArg color e))]
  real _ j := by rw [row_apply]; split <;> rfl

lemma agRow (i : Axis) : AGRow t i.color i.row where
  toBlockRow := i.blockRow
  rat j := by rw [row_apply]; split <;> simp
  int := by intro j _; rw [row_apply]; split <;> simp

lemma goodRow (i : Axis) (hi : i.div = true) : GoodRow i.color i.row where
  toBlockRow := i.blockRow
  rat := (i.agRow (t := true)).rat
  divided := by
    intro j hj
    rw [row_apply, ite_eq_right]
    rintro rfl
    simp [hi] at hj

lemma sq_eq (i : Axis) : i.sq = single i i 1 := by
  ext1
  simp only [sq, outer_apply, row_apply, single_apply, ite_and,
    ite_mul, apply_ite star, star_one, star_zero, one_mul, zero_mul]

lemma sq_apply (i j k : Axis) : i.sq j k = if j = i ∧ k = i then 1 else 0 :=
  i.sq_eq ▸ single_apply ..

lemma sq_off (i : Axis) {j k : Axis} (ne : j ≠ k) : i.sq j k = 0 := by
  rw [sq_apply, ite_eq_right (fun h => ne (h.1.trans h.2.symm))]

lemma sq_eq_proj (i : Axis) : i.sq = projW {i} := by
  simp [sq_eq, projW, proj, diag]

lemma realWidth (i : Axis) : RealWidth i.sq :=
  ⟨i.blockRow.outer, fun _ _ _ => i.sq_off⟩

lemma rawWidth (i : Axis) : RawWidth t i.sq := i.agRow.outer

lemma goodWidth (i : Axis) (hi : i.div = true) : GoodWidth i.sq := (i.goodRow hi).outer

lemma nsmul_sq (n : ℕ) (i : Axis) : n • i.sq = single i i (n : ℂ) := by
  rw [sq_eq]
  ext1
  simp [single_apply]

lemma two_smul_sq (i : Axis) : 2 • i.sq = single i i 2 := by
  simpa only [Nat.cast_ofNat] using nsmul_sq 2 i

@[simp] lemma row_vecMul (i : Axis) (A : Width) : A.vecMul i.row = A.rf i := by
  ext1 j
  rw [vecMul, rf_apply, (Cols.row (support_row_subset (Finset.mem_singleton_self i))).mul_apply]
  simp

end Axis

lemma pullW_outer (A : Width) (x : MarkRow) : pullW A (outer x) = outer (A.vecMul x) :=
  (outer_vecMul ..).symm

lemma pullW_sq (A : Width) (i : Axis) : pullW A i.sq = outer (A.rf i) := by
  rw [Axis.sq, pullW_outer, i.row_vecMul]

lemma FMat.In.sq (hi : i ∈ J) : i.sq.In J := .outer (Axis.support_row_subset hi)

lemma GoodRowIn.axis (hi : i ∈ J) (hc : i.color = c) (hd : i.div = true) :
    GoodRowIn J c i.row :=
  ⟨hc ▸ i.goodRow hd, Axis.support_row_subset hi⟩

lemma RealRowIn.axis (hi : i ∈ J) (hc : i.color = c) (hd : i.div = true) :
    RealRowIn J c i.row :=
  ⟨hc ▸ (i.goodRow hd).toRealRow, Axis.support_row_subset hi⟩

lemma GoodWidthIn.sq (hi : i ∈ J) (hd : i.div = true) : GoodWidthIn J i.sq :=
  ⟨i.goodWidth hd, .sq hi⟩

lemma RealWidthIn.sq (hi : i ∈ J) : RealWidthIn J i.sq :=
  ⟨i.realWidth, .sq hi⟩

end OAI.NumberTheory.BSD
