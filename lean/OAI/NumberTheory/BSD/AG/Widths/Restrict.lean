module

public import OAI.NumberTheory.BSD.AG.Widths.Row

/-!
# Diagonal matrices, scope restriction and renaming
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}

/-! ### Diagonal substitutions -/

variable {d : Axis → ℂ}

private lemma diag_ne {i j : Axis} (h : diag J d i j ≠ 0) :
    i ∈ J ∧ i = j := by
  rw [diag_apply] at h
  exact of_not_not fun ne => h (ite_eq_right ne)

lemma RealMatrix.diag (h : ∀ i ∈ J, (d i).im = 0) : RealMatrix (diag J d) := by
  intro i j
  rw [diag_apply]
  split
  · rename_i e; exact h i e.1
  · rfl

lemma RealSubst.diag (h : ∀ i ∈ J, i.color = .E → (d i).im = 0) :
    RealSubst (diag J d) where
  cross := by
    intro i j ne; by_contra nz
    exact ne (congrArg _ (diag_ne nz).2)
  real := by
    intro i j hi
    rw [diag_apply]
    split
    · rename_i e; exact h i e.1 hi
    · rfl
  lower := by
    intro i j hi hj; by_contra nz
    rw [(diag_ne nz).2, hj] at hi
    contradiction
  ordinary := by
    intro i j k _ ne nz; by_contra nz'
    exact ne ((diag_ne nz).2.symm.trans (diag_ne nz').2)

lemma RatBlock.diag (h : ∀ i ∈ J, i.color = .E → (d i).im = 0)
    (q : ∀ i ∈ J, d i ∈ QI) : RatBlock (diag J d) where
  toBlock := (RealSubst.diag h).toBlock
  rat i j := by
    rw [diag_apply]
    split
    · rename_i e; exact q i e.1
    · exact QI.zero_mem

lemma Axis.isDiv_mono {i : Axis} (h : s ≤ t) : i.isDiv s ≤ i.isDiv t := by
  cases s <;> cases t <;> simp_all
  exact False.elim ((by decide : ¬true ≤ false) h)

lemma AGSubst.mode {s' t' : Bool} (ha : AGSubst s t A) (hs : s ≤ s') (ht : t' ≤ t) :
    AGSubst s' t' A where
  toRatBlock := ha.toRatBlock
  int := by
    intro i j hj
    apply ha.int
    exact bot_unique ((j.isDiv_mono hs).trans_eq hj)
  lower := by
    intro i j hi hj
    apply ha.lower
    · exact top_unique (hi.symm.le.trans (i.isDiv_mono ht))
    · exact bot_unique ((j.isDiv_mono hs).trans_eq hj)

lemma AGSubst.diag (h : ∀ i ∈ J, i.color = .E → (d i).im = 0)
    (q : ∀ i ∈ J, d i ∈ QI)
    (z : ∀ i ∈ J, i.isDiv t = false → d i ∈ ZI) :
    AGSubst t t (diag J d) where
  toRatBlock := .diag h q
  lower := by
    intro i j hi hj; by_contra nz
    rw [(diag_ne nz).2, hj] at hi
    contradiction
  int := by
    intro i j hj
    rw [diag_apply]
    split
    · rename_i e
      rcases e with ⟨hi, rfl⟩
      exact z i hi hj
    · exact ZI.zero_mem

lemma GoodSubst.diag (h : ∀ i ∈ J, i.color = .E → (d i).im = 0)
    (q : ∀ i ∈ J, d i ∈ QI) (z : ∀ i ∈ J, i.div = false → d i ∈ ZI) :
    GoodSubst (diag J d) :=
  ⟨.diag h q z, (RealSubst.diag h).ordinary⟩

lemma RealMatrix.proj : RealMatrix (projW J) := .diag fun _ _ => rfl

lemma AGSubst.proj : AGSubst t t (projW J) :=
  .diag (fun _ _ _ => rfl) (fun _ _ => QI.one_mem) (fun _ _ _ => ZI.one_mem)

lemma RealSubst.proj : RealSubst (projW J) := .diag fun _ _ _ => rfl

lemma GoodSubst.proj : GoodSubst (projW J) := ⟨.proj, RealSubst.proj.ordinary⟩

lemma RatBlock.proj : RatBlock (projW J) := GoodSubst.proj.toRatBlock

lemma Block.proj : Block (projW J) := RatBlock.proj.toBlock

/-! ### Restriction -/

lemma pullW_proj (J : Scope) (W : Width) :
    pullW (projW J) W = W.restrict J J := by
  rw [pullW, star_proj]
  rfl

lemma FMat.In.pullW_proj (hs : W.In J) :
    pullW (projW J) W = W := by
  rw [BSD.pullW_proj]
  exact hs.restrict_eq

lemma RealMatrix.restrict (h : RealMatrix A) (I J : Scope) :
    RealMatrix (A.restrict I J) :=
  .mul (.mul .proj h) .proj

lemma Block.restrict (h : Block A) (I J : Scope) :
    Block (A.restrict I J) :=
  .mul (.mul .proj h) .proj

lemma RatBlock.restrict (h : RatBlock A) (I J : Scope) :
    RatBlock (A.restrict I J) :=
  .mul (.mul .proj h) .proj

lemma AGSubst.restrict (h : AGSubst s t A) (I J : Scope) :
    AGSubst s t (A.restrict I J) :=
  .mul (.mul .proj h) .proj

lemma RealSubst.restrict (h : RealSubst A) (I J : Scope) :
    RealSubst (A.restrict I J) :=
  .mul (.mul .proj h) .proj

lemma GoodSubst.restrict (h : GoodSubst A) (I J : Scope) :
    GoodSubst (A.restrict I J) :=
  .mul (.mul .proj h) .proj

lemma BlockWidth.restrict (h : BlockWidth W) (J : Scope) :
    BlockWidth (W.restrict J J) :=
  BSD.pullW_proj J W ▸ h.pullW .proj

lemma RawWidth.restrict (h : RawWidth t W) (J : Scope) :
    RawWidth t (W.restrict J J) :=
  BSD.pullW_proj J W ▸ h.pullW .proj

lemma AGWidth.restrict (h : AGWidth t W) (J : Scope) :
    AGWidth t (W.restrict J J) :=
  BSD.pullW_proj J W ▸ h.pullW .proj

lemma RealWidth.restrict (h : RealWidth W) (J : Scope) :
    RealWidth (W.restrict J J) :=
  BSD.pullW_proj J W ▸ h.pullW .proj

lemma GoodWidth.restrict (h : GoodWidth W) (J : Scope) :
    GoodWidth (W.restrict J J) :=
  BSD.pullW_proj J W ▸ h.pullW .proj

lemma RawWidth.mode (h : RawWidth s W) (hst : s ≤ t) :
    RawWidth t W := by
  obtain ⟨_, hs⟩ := W.exists_in
  exact hs.pullW_proj ▸ h.pullW (AGSubst.proj.mode hst le_rfl)

lemma AGWidth.mode (h : AGWidth s W) (hst : s ≤ t) :
    AGWidth t W := by
  obtain ⟨_, hs⟩ := W.exists_in
  exact hs.pullW_proj ▸ h.pullW (AGSubst.proj.mode hst le_rfl)

lemma AGRow.mode (h : AGRow s c x) (hst : s ≤ t) :
    AGRow t c x where
  toBlockRow := h.toBlockRow
  rat := h.rat
  int := by
    intro i hi
    apply h.int
    exact bot_unique ((i.isDiv_mono hst).trans_eq hi)

lemma RealWidthIn.restrict (h : RealWidthIn I W) (J : Scope) :
    RealWidthIn J (W.restrict J J) :=
  ⟨h.1.restrict J, .restrict⟩

lemma GoodWidthIn.restrict (h : GoodWidthIn I W) (J : Scope) :
    GoodWidthIn J (W.restrict J J) :=
  ⟨h.1.restrict J, .restrict⟩

/-! ### Diagonal widths -/

lemma RealWidth.diag (h : ∀ i ∈ J, (d i).im = 0) : RealWidth (diag J d) where
  toBlock := (RealSubst.diag fun i hi _ => h i hi).toBlock
  herm := by
    rw [star_eq_adj, adj_diag]
    ext1 i j
    rw [diag_apply, diag_apply]
    split
    · rename_i e; exact Complex.conj_eq_iff_im.mpr (h i e.1)
    · rfl
  ordinary := by
    intro i j _ ne; by_contra nz
    exact ne (diag_ne nz).2

lemma RealWidth.proj : RealWidth (projW J) := .diag fun _ _ => rfl

lemma RawWidth.diag (h : ∀ i ∈ J, (d i).im = 0)
    (q : ∀ i ∈ J, d i ∈ QI)
    (z : ∀ i ∈ J, i.isDiv t = false → d i ∈ ZI) :
    RawWidth t (diag J d) :=
  let ha := AGSubst.diag (fun i hi _ => h i hi) q z
  ⟨(RealWidth.diag h).toBlockWidth, ha.rat, fun _ _ _ e => ha.int e⟩

lemma RawWidth.proj : RawWidth t (projW J) :=
  .diag (fun _ _ => rfl) (fun _ _ => QI.one_mem) (fun _ _ _ => ZI.one_mem)

lemma GoodWidth.diag (h : ∀ i ∈ J, (d i).im = 0)
    (q : ∀ i ∈ J, d i ∈ QI)
    (e : ∀ i ∈ J, i.div = false → d i / 2 ∈ ZI) :
    GoodWidth (diag J d) where
  toRealWidth := .diag h
  rat := (RatBlock.diag (fun i hi _ => h i hi) q).rat
  even := by
    intro i hi
    rw [diag_apply]
    split
    · rename_i g; exact e i g.1 hi
    · rw [zero_div]; exact ZI.zero_mem

lemma sum_sq (J : Scope) : (∑ i ∈ J, i.sq) = projW J := by
  simp only [Axis.sq_eq]
  rfl

lemma GoodWidth.two_smul_proj : GoodWidth (2 • projW J) := by
  rw [← sum_sq, Finset.smul_sum]
  exact .sum fun i _ => i.goodWidth_two_smul

lemma GoodWidth.proj (h : AllDiv J) : GoodWidth (projW J) :=
  h.goodWidth .proj (star_proj _) In.proj.1

lemma RealWidthIn.proj : RealWidthIn J (projW J) := ⟨.proj, .proj⟩

lemma GoodWidthIn.proj (h : AllDiv J) : GoodWidthIn J (projW J) := ⟨.proj h, .proj⟩

lemma GoodWidthIn.two_smul_proj : GoodWidthIn J (2 • projW J) :=
  ⟨.two_smul_proj, In.proj.smul _⟩

lemma pullW_diag_apply (J : Scope) (d : Axis → ℂ) (W : Width) (i j : Axis) :
    pullW (diag J d) W i j =
      if i ∈ J ∧ j ∈ J then star (d i) * W i j * d j else 0 := by
  rw [pullW, star_eq_adj, adj_diag, mul_diag_apply, diag_mul_apply]
  by_cases hj : j ∈ J <;> simp [hj, ite_mul]

/-! ### Renaming -/

variable {f : Axis → Axis}

private lemma graph_ne {i j : Axis} (nz : graphW J f i j ≠ 0) : i ∈ J ∧ f i = j := by
  rw [graph_apply] at nz
  exact of_not_not fun ne => nz (ite_eq_right ne)

lemma RealMatrix.graph : RealMatrix (graphW J f) := by
  intro i j; rw [graph_apply]; split <;> rfl

lemma AGSubst.graph (hc : ∀ i ∈ J, (f i).color = i.color)
    (hd : ∀ i ∈ J, i.isDiv t = true → (f i).isDiv s = true) :
    AGSubst s t (graphW J f) where
  cross := by
    intro i j ne; by_contra nz
    obtain ⟨hi, rfl⟩ := graph_ne nz
    exact ne (hc i hi).symm
  real := fun i j _ => RealMatrix.graph i j
  rat i j := by rw [graph_apply]; split <;> simp
  int := by intro i j _; rw [graph_apply]; split <;> simp
  lower := by
    intro i j di dj; by_contra nz
    obtain ⟨hi, rfl⟩ := graph_ne nz
    exact (by decide : true ≠ false) ((hd i hi di).symm.trans dj)

lemma GoodSubst.graph (hc : ∀ i ∈ J, (f i).color = i.color)
    (hd : ∀ i ∈ J, i.div = true → (f i).div = true) :
    GoodSubst (graphW J f) where
  toAGSubst := .graph hc hd
  ordinary := by
    intro i j k _ ne nz; by_contra nz'
    exact ne ((graph_ne nz).2.symm.trans (graph_ne nz').2)

lemma Renames.agSubst (h : Renames J f) : AGSubst t t (graphW J f) :=
  .graph h.color fun i hi => by cases t <;> simp [h.div i hi]

lemma Renames.goodSubst (h : Renames J f) : GoodSubst (graphW J f) :=
  .graph h.color fun i hi hd => (h.div i hi).trans hd

lemma Renames.realSubst (h : Renames J f) : RealSubst (graphW J f) :=
  h.goodSubst.toRealSubst

lemma graphW_cols (J : Scope) (f : Axis → Axis) :
    (graphW J f).Cols (J.image f) :=
  .graph fun _ => Finset.mem_image_of_mem _

lemma RealWidthIn.rename (hw : RealWidthIn J W) (h : Renames J f) :
    RealWidthIn (J.image f) (BSD.pullW (graphW J f) W) :=
  hw.pullW h.realSubst (graphW_cols ..)

lemma RealRowIn.rename (hx : RealRowIn J c x) (h : Renames J f) :
    RealRowIn (J.image f) c ((graphW J f).vecMul x) :=
  hx.vecMul h.realSubst (graphW_cols ..)

lemma GoodWidthIn.rename (hw : GoodWidthIn J W) (h : Renames J f) :
    GoodWidthIn (J.image f) (BSD.pullW (graphW J f) W) :=
  hw.pullW h.goodSubst (graphW_cols ..)

lemma GoodRowIn.rename (hx : GoodRowIn J c x) (h : Renames J f) :
    GoodRowIn (J.image f) c ((graphW J f).vecMul x) :=
  hx.vecMul h.goodSubst (graphW_cols ..)

lemma pullW_star_graph_apply (J : Scope) (f : Axis → Axis) (W : Width) (i j : Axis) :
    pullW (star (graphW J f)) W i j =
      if i ∈ J ∧ j ∈ J then W (f i) (f j) else 0 := by
  rw [pullW, star_star, star_eq_adj, mul_adj_graph_apply, graph_mul_apply]
  by_cases hj : j ∈ J <;> simp [hj]

lemma pullW_graph_image_of_injOn (h : Set.InjOn f J) (W : Width) {i j : Axis}
    (hi : i ∈ J) (hj : j ∈ J) :
    pullW (graphW J f) W (f i) (f j) = W i j := by
  have e := pullW_star_graph_apply J f (pullW (graphW J f) W) i j
  rw [ite_eq_left (And.intro hi hj)] at e
  rw [← e, pullW_pullW,
      star_eq_adj, graph_mul_adj_self h, pullW_proj, restrict_apply, ite_eq_left (And.intro hi hj)]

lemma Renames.pullW_apply (h : Renames J f) (W : Width) {i j : Axis}
    (hi : i ∈ J) (hj : j ∈ J) :
    pullW (graphW J f) W (f i) (f j) = W i j :=
  pullW_graph_image_of_injOn h.inj W hi hj

lemma Axis.row_vecMul_graph (i : Axis) (hi : i ∈ J) (f : Axis → Axis) :
    (graphW J f).vecMul i.row = (f i).row := by
  ext1 j
  simp [graphW, graph_apply, hi, row_apply, eq_comm]

lemma pullW_graph_sq {i : Axis} (hi : i ∈ J) (f : Axis → Axis) :
    pullW (graphW J f) i.sq = (f i).sq := by
  rw [Axis.sq, pullW_outer, i.row_vecMul_graph hi]

end OAI.NumberTheory.BSD
