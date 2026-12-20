module

public import OAI.NumberTheory.BSD.AG.Widths.Pull
public import OAI.NumberTheory.BSD.AG.Widths.PullOK

/-!
# Building substitutions row-by-row
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}

/-! ### Doubled widths -/

lemma RawWidth.two_smul (h : RawWidth t W) : AGWidth t (2 • W) where
  toRawWidth := h.nsmul _
  evenM := by
    intro i j hi hj _
    simpa [FMat.smul_apply, two_mul] using h.int hi hj

lemma AGRow.two_smul_outer (h : AGRow t c x) : AGWidth t (2 • FMat.outer x) :=
  h.outer.two_smul

lemma Axis.goodWidth_two_smul (i : Axis) : GoodWidth (2 • i.sq) where
  toRealWidth := i.realWidth.nsmul _
  rat := ((i.rawWidth (t := false)).nsmul 2).rat
  even := by
    intro j hj
    have h := (i.rawWidth (t := true)).int hj hj
    rw [two_smul, FMat.add_apply, add_self_div_two]
    exact h

lemma GoodWidth.single_two (i : Axis) : GoodWidth (single i i 2) :=
  i.two_smul_sq ▸ i.goodWidth_two_smul

lemma GoodWidthIn.single_two {i : Axis} (hi : i ∈ J) : GoodWidthIn J (single i i 2) :=
  ⟨.single_two _, .single hi hi⟩

lemma BlockRow.crossW (h : BlockRow c x) (g : BlockRow c y) :
    BlockWidth (crossW x y) :=
  ((h.add g).outer.sub h.outer).sub g.outer

lemma RealRow.crossW (h : RealRow c x) (g : RealRow c y) :
    RealWidth (crossW x y) :=
  ((h.add g).outer.sub h.outer).sub g.outer

lemma GoodRow.crossW (h : GoodRow c x) (g : GoodRow c y) :
    GoodWidth (crossW x y) :=
  ((h.add g).outer.sub h.outer).sub g.outer

lemma AGRow.crossW (h : AGRow t c x) (g : AGRow t c y) :
    RawWidth t (crossW x y) :=
  ((h.add g).outer.sub h.outer).sub g.outer

lemma RealRowIn.crossW (h : RealRowIn J c x) (g : RealRowIn J c y) :
    RealWidthIn J (crossW x y) :=
  ((h.add g).outer.sub h.outer).sub g.outer

lemma GoodRowIn.crossW (h : GoodRowIn J c x) (g : GoodRowIn J c y) :
    GoodWidthIn J (crossW x y) :=
  ((h.add g).outer.sub h.outer).sub g.outer

lemma pullW_crossW (A : Width) (x y : MarkRow) :
    pullW A (crossW x y) = crossW (A.vecMul x) (A.vecMul y) := by
  have e : A.vecMul (x + y) = A.vecMul x + A.vecMul y := by
    obtain ⟨_, hs⟩ := A.exists_rows
    ext1
    simp only [Finsupp.add_apply, hs.vecMul_apply, _root_.add_mul, Finset.sum_add_distrib]
  simp only [crossW, pullW_sub, pullW_outer, e]

/-! ### Reading rows -/

lemma Block.rf (h : Block A) (i : Axis) : BlockRow i.color (A.rf i) :=
  ⟨fun _ ne => h.cross (Ne.symm ne), fun e _ => h.real e⟩

lemma RatBlock.rf (h : RatBlock A) (i : Axis) : RatRow i.color (A.rf i) :=
  ⟨h.toBlock.rf i, h.rat i⟩

lemma AGSubst.rf (h : AGSubst s t A) (i : Axis) : AGRow s i.color (A.rf i) :=
  ⟨h.toBlock.rf i, h.rat i, fun _ e => h.int e⟩

lemma RealSubst.rf (h : RealSubst A) {i : Axis} (hi : i.div = true) :
    RealRow i.color (A.rf i) :=
  ⟨h.toBlock.rf i, fun _ => h.lower hi⟩

lemma AGSubst.goodRow (h : AGSubst true t A) {i : Axis} (hi : i.isDiv t = true) :
    GoodRow i.color (A.rf i) :=
  ⟨⟨h.toBlock.rf i, fun _ => h.lower hi⟩, h.rat i⟩

lemma GoodSubst.rf (h : GoodSubst A) {i : Axis} (hi : i.div = true) :
    GoodRow i.color (A.rf i) := h.toAGSubst.goodRow hi

lemma RealSubst.rf_cases (h : RealSubst A) (i : Axis) :
    RealRow i.color (A.rf i) ∨
    ∃ j : Axis, j.div = false ∧ A i j ≠ 0 ∧ A.rf i = A i j • j.row := by
  by_cases d : ∀ j : Axis, j.div = false → A i j = 0
  · exact .inl ⟨h.toBlock.rf i, fun j hj => d j hj⟩
  push Not at d
  obtain ⟨j, hj, ne⟩ := d
  refine .inr ⟨j, hj, ne, ?_⟩
  ext1 k
  by_cases e : k = j
  · subst k
    simp
  · simp [Axis.row_apply, e, h.ordinary hj (Ne.symm e) ne]

lemma GoodSubst.rf_cases (h : GoodSubst A) (i : Axis) :
    GoodRow i.color (A.rf i) ∨
    ∃ j : Axis, j.div = false ∧ A i j ≠ 0 ∧ A.rf i = A i j • j.row :=
  (h.toRealSubst.rf_cases i).imp_left fun g => ⟨g, h.rat i⟩

lemma RealWidth.rf (h : RealWidth W) {i : Axis} (hi : i.div = true) :
    RealRow i.color (W.rf i) where
  toBlockRow := h.toBlock.rf i
  divided := by
    intro j hj
    apply h.ordinary' hj
    rintro rfl
    simp [hi] at hj

lemma GoodWidth.rf (h : GoodWidth W) {i : Axis} (hi : i.div = true) :
    GoodRow i.color (W.rf i) :=
  ⟨h.toRealWidth.rf hi, h.rat i⟩

lemma Block.cf (h : Block A) (i : Axis) : BlockRow i.color (A.cf i) :=
  ⟨fun _ e => h.cross e, fun e _ => h.real' e⟩

lemma RatBlock.cf (h : RatBlock A) (i : Axis) : RatRow i.color (A.cf i) :=
  ⟨h.toBlock.cf i, fun j => h.rat j i⟩

lemma Block.of_rows (h : ∀ i : Axis, BlockRow i.color (A.rf i)) : Block A :=
  ⟨fun i _ ne => (h i).cross (Ne.symm ne), fun i j e => (h i).real e j⟩

lemma RatBlock.of_rows (h : ∀ i : Axis, RatRow i.color (A.rf i)) : RatBlock A :=
  ⟨.of_rows fun i => (h i).toBlockRow, fun i => (h i).rat⟩

lemma AGSubst.of_rows (h : ∀ i : Axis, AGRow s i.color (A.rf i))
    (l : ∀ ⦃i j : Axis⦄, i.isDiv t = true → j.isDiv s = false → A i j = 0) :
    AGSubst s t A :=
  ⟨.of_rows fun i => (h i).toRatRow, fun i _ e => (h i).int e, l⟩

lemma RealSubst.of_rows (h : ∀ i : Axis, RealRow i.color (A.rf i)) : RealSubst A where
  toBlock := .of_rows fun i => (h i).toBlockRow
  lower := fun i _ _ e => (h i).divided e
  ordinary := fun i _ _ hj _ ne => (ne ((h i).divided hj)).elim

lemma GoodSubst.of_rows (h : ∀ i : Axis, GoodRow i.color (A.rf i)) : GoodSubst A :=
  ⟨.of_rows (fun i => (h i).toAGRow) (fun i _ _ e => (h i).divided e),
   (RealSubst.of_rows (fun i => (h i).toRealRow)).ordinary⟩

/-! ### Gluing criteria -/

lemma Block.glue
    (h : ∀ i, ∃ B : Width, Block B ∧ ∀ j, A i j = B i j) : Block A where
  cross := by
    intro i j ne
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq]
    exact @hb.cross i j ne
  real := by
    intro i j e
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq]
    exact @hb.real i j e

lemma RatBlock.glue
    (h : ∀ i, ∃ B : Width, RatBlock B ∧ ∀ j, A i j = B i j) : RatBlock A where
  toBlock := .glue fun i => (h i).imp fun _ hb => ⟨hb.1.toBlock, hb.2⟩
  rat := by
    intro i j
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq]
    exact @hb.rat i j

lemma AGSubst.glue
    (h : ∀ i, ∃ B : Width, AGSubst s t B ∧ ∀ j, A i j = B i j) : AGSubst s t A where
  toRatBlock := .glue fun i => (h i).imp fun _ hb => ⟨hb.1.toRatBlock, hb.2⟩
  int := by
    intro i j hj
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq]
    exact @hb.int i j hj
  lower := by
    intro i j hi hj
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq]
    exact @hb.lower i j hi hj

lemma RealSubst.glue
    (h : ∀ i, ∃ B : Width, RealSubst B ∧ ∀ j, A i j = B i j) : RealSubst A where
  toBlock := .glue fun i => (h i).imp fun _ hb => ⟨hb.1.toBlock, hb.2⟩
  lower := by
    intro i j hi hj
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq]
    exact @hb.lower i j hi hj
  ordinary := by
    intro i j k hj ne
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq, eq]
    exact @hb.ordinary i j k hj ne

lemma GoodSubst.glue
    (h : ∀ i, ∃ B : Width, GoodSubst B ∧ ∀ j, A i j = B i j) : GoodSubst A where
  toAGSubst := .glue fun i => (h i).imp fun _ hb => ⟨hb.1.toAGSubst, hb.2⟩
  ordinary := by
    intro i j k hj ne
    obtain ⟨_, hb, eq⟩ := h i
    rw [eq, eq]
    exact @hb.ordinary i j k hj ne

private lemma glue_add {P : Width → Prop}
    (ha : P A) (hb : P B) (sa : A.Rows I) (sb : B.Rows J) (d : Disjoint I J) (i : Axis) :
    ∃ C : Width, P C ∧ ∀ j, (A+B) i j = C i j := by
  by_cases hi : i ∈ I
  · exact ⟨A, ha, fun _ => by rw [FMat.add_apply, sb (Finset.disjoint_left.mp d hi), add_zero]⟩
  · exact ⟨B, hb, fun _ => by rw [FMat.add_apply, sa hi, zero_add]⟩

lemma RealSubst.add_disjoint (ha : RealSubst A) (hb : RealSubst B)
    (sa : A.Rows I) (sb : B.Rows J) (d : Disjoint I J) :
    RealSubst (A+B) :=
  .glue (glue_add ha hb sa sb d)

lemma GoodSubst.add_disjoint (ha : GoodSubst A) (hb : GoodSubst B)
    (sa : A.Rows I) (sb : B.Rows J) (d : Disjoint I J) :
    GoodSubst (A+B) :=
  .glue (glue_add ha hb sa sb d)

/-! ### Single-row matrices -/

variable {i : Axis}

private lemma rowAt_row {P : Color → MarkRow → Prop} (h : P c x) (hi : i.color = c)
    (z : ∀ c', P c' 0) (k : Axis) :
    P k.color ((rowAt i x).rf k) := by
  by_cases e : k = i
  · subst k
    have e : (rowAt i x).rf i = x := by ext1; simp [rowAt_apply]
    rw [e, hi]
    exact h
  have eq : (rowAt i x).rf k = 0 := by ext1; simp [rowAt_apply, e]
  rw [eq]
  exact z _

lemma BlockRow.rowAt (h : BlockRow c x) (hi : i.color = c) :
    Block (rowAt i x) :=
  .of_rows (rowAt_row h hi fun _ => .zero)

lemma RatRow.rowAt (h : RatRow c x) (hi : i.color = c) :
    RatBlock (rowAt i x) :=
  .of_rows (rowAt_row h hi fun _ => .zero)

lemma RealRow.rowAt (h : RealRow c x) (hi : i.color = c) :
    RealSubst (rowAt i x) :=
  .of_rows (rowAt_row h hi fun _ => .zero)

lemma GoodRow.rowAt (h : GoodRow c x) (hi : i.color = c) :
    GoodSubst (rowAt i x) :=
  .of_rows (rowAt_row h hi fun _ => .zero)

lemma AGRow.rowAt (h : AGRow s c x) (hi : i.color = c) (hd : i.isDiv t = false) :
    AGSubst s t (rowAt i x) :=
  .of_rows (rowAt_row h hi fun _ => .zero) (by
    intro k j hk _
    rw [rowAt_apply, ite_eq_right]
    rintro rfl
    simp [hd] at hk)

/-! ### Pulling back rows -/

private lemma rf_rowAt_mul (i : Axis) :
    (rowAt i x * A).rf i = A.vecMul x := by
  obtain ⟨_, hs⟩ := A.exists_rows
  ext1
  simp [hs.mul_apply, hs.vecMul_apply, rowAt_apply]

lemma BlockRow.vecMul (h : BlockRow c x) (ha : Block A) :
    BlockRow c (A.vecMul x) := by
  let i : Axis := ⟨c, true, 0⟩
  rw [← rf_rowAt_mul i]
  exact ((h.rowAt (i := i) rfl).mul ha).rf i

lemma RatRow.vecMul (h : RatRow c x) (ha : RatBlock A) :
    RatRow c (A.vecMul x) := by
  let i : Axis := ⟨c, true, 0⟩
  rw [← rf_rowAt_mul i]
  exact ((h.rowAt (i := i) rfl).mul ha).rf i

lemma RealRow.vecMul (h : RealRow c x) (ha : RealSubst A) :
    RealRow c (A.vecMul x) := by
  let i : Axis := ⟨c, true, 0⟩
  rw [← rf_rowAt_mul i]
  exact ((h.rowAt (i := i) rfl).mul ha).rf (i := i) rfl

lemma AGRow.vecMul (h : AGRow t c x) (ha : AGSubst s t A) :
    AGRow s c (A.vecMul x) := by
  let i : Axis := ⟨c, false, 0⟩
  rw [← rf_rowAt_mul i]
  exact ((h.rowAt (i := i) (t := false) rfl rfl).mul ha).rf i

lemma GoodRow.vecMul_ag (h : GoodRow c x) (ha : AGSubst true true A) :
    GoodRow c (A.vecMul x) := by
  let i : Axis := ⟨c, true, 0⟩
  rw [← rf_rowAt_mul i]
  exact ((h.rowAt (i := i) rfl).toAGSubst.mul ha).goodRow (i := i) rfl

lemma GoodRow.vecMul (h : GoodRow c x) (ha : GoodSubst A) :
    GoodRow c (A.vecMul x) :=
  h.vecMul_ag ha.toAGSubst

lemma GoodRowIn.vecMul (h : GoodRowIn I c x) (ha : GoodSubst A) (s : A.Cols J) :
    GoodRowIn J c (A.vecMul x) :=
  ⟨h.1.vecMul ha, s.mul.support_rf _⟩

lemma RealRowIn.vecMul (h : RealRowIn I c x) (ha : RealSubst A) (s : A.Cols J) :
    RealRowIn J c (A.vecMul x) :=
  ⟨h.1.vecMul ha, s.mul.support_rf _⟩

/-! ### Simple columns under composition -/

private lemma simple_mul_entry {j : Axis} (oj : j.isDiv s = false) (cj : j.color = .M)
    (g : SimpleCols s B) (gb : AGSubst s t B) :
    (∀ i, (A * B) i j = 0) ∨
    ∃ k : Axis, k.isDiv t = false ∧ k.color = .M ∧
      ∀ i, (A * B) i j = A i k * B k j := by
  obtain ⟨u, hs⟩ := B.exists_rows
  by_cases h : ∀ k, B k j = 0
  · left
    intro i
    simp [hs.mul_apply, h]
  right
  push Not at h
  obtain ⟨k, hk⟩ := h
  have hu : k ∈ u := Classical.byContradiction fun e => hk (hs e)
  refine ⟨k, gb.tgt_ord oj hk, (gb.same_color hk).trans cj, fun i => ?_⟩
  rw [hs.mul_apply, Finset.sum_eq_single_of_mem k hu]
  intro l _ ne
  rw [(g.single oj cj ne).resolve_right hk, mul_zero]

lemma SimpleCols.mul (h : SimpleCols t A) (g : SimpleCols s B) (gb : AGSubst s t B) :
    SimpleCols s (A * B) where
  single := by
    intro j oj cj i l ne
    rcases simple_mul_entry (A := A) oj cj g gb with h0 | ⟨k, ok, ck, e⟩
    · exact .inl (h0 i)
    rw [e, e]
    rcases h.single ok ck ne with eq|eq
    · left; rw [eq, zero_mul]
    · right; rw [eq, zero_mul]
  pure := by
    intro j oj cj i
    rcases simple_mul_entry (A := A) oj cj g gb with h0 | ⟨k, ok, ck, e⟩
    · rw [h0]
      exact .inl rfl
    rw [e]
    rcases h.pure ok ck i with hi|hi <;>
      rcases g.pure oj cj k with hk|hk <;> simp [hi, hk]

lemma PureRow.vecMul (h : PureRow t x) (ha : AGSubst s t A) (g : SimpleCols s A) :
    PureRow s (A.vecMul x) := by
  let a : Axis := default
  rw [← rf_rowAt_mul a]
  exact ((h.rowAt a).mul g ha).pureRow a

end OAI.NumberTheory.BSD
