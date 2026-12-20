module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Space

/-!
# Basis and dimension

* Extend an independent row set to a row basis.
* The rank is the cardinality of any such basis, equal to the trace of
  the row projector and to the column rank.
* Various rank rules for sums/products/etc.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ η δ : Type}

section Basis

@[simp] theorem rowProj_pick (s : Finset ι) : (pick s).rowProj = diagId s := by
  rw [rowProj, pinv_of_mul_adj _ (pick_mul_adj s), adj_mul_pick]

@[simp] theorem rowLE_pick {s : Finset ι} {B : QMat η ι} : B.RowLE (pick s) ↔ B.Cols s := by
  rw [rowLE_iff_mul_rowProj, rowProj_pick, mul_diagId_eq_self]

variable {A : QMat ι κ} {s t : Finset ι}

theorem isFullRow_pick_mul_iff :
    (pick s * A).IsFullRow ↔ ∀ v : QRow ι, v.Cols s → v * A = 0 → v = 0 := by
  constructor
  · intro h v hv he
    obtain ⟨x, rfl⟩ := rowLE_pick.mpr hv
    rw [mul_assoc] at he
    rw [h x he, zero_mul]
  · intro h x he
    rw [← mul_assoc] at he
    exact isFullRow_pick s _ (h _ ((cols_pick _).mul _) he)

theorem isFullRow_pick_mul_subset (h : (pick t * A).IsFullRow) (hst : s ⊆ t) :
    (pick s * A).IsFullRow := by
  rw [isFullRow_pick_mul_iff] at *
  exact fun v hv => h v (hv.mono hst)

theorem isFullRow_pick_mul_insert [DecidableEq ι] (h : (pick s * A).IsFullRow)
    {i : ι} (hi : ¬ (unitRow i * A).RowLE (pick s * A)) :
    (pick (insert i s) * A).IsFullRow := by
  rw [isFullRow_pick_mul_iff] at h ⊢
  intro v hv he
  let q := v () i
  let w := v - scalar q * unitRow i
  have hw : w.Cols s := by
    rintro ⟨⟩ j hj
    rw [show w = v - scalar q * unitRow i from rfl, sub_apply, scalar_mul_apply, unitRow_apply] at hj
    by_cases e : j = i
    · subst j; simp [q] at hj
    simp [e] at hj
    exact (Finset.mem_insert.mp (hv hj)).resolve_left e
  obtain hq | hq := eq_or_ne q 0
  · have : w = v := by simp [w, hq]
    exact h v (this ▸ hw) he
  exfalso; apply hi
  have hwA : w * A = -(scalar q * (unitRow i * A)) := by
    unfold w; rw [sub_mul, he, zero_sub, mul_assoc]
  have hiA : unitRow i * A = scalar q⁻¹ * (-(w * A)) := by
    rw [hwA, neg_neg, ← mul_assoc, ← scalar_mul, inv_mul_cancel₀ hq, scalar_one, one_mul]
  rw [hiA]
  exact ((rowLE_pick.mpr hw).mul_right A).neg.mul_left _

theorem Rows.indep_subset (hA : A.Rows s) (ht : (pick t * A).IsFullRow) : t ⊆ s := by
  intro i hi
  by_contra hi'
  apply ht.row_ne_zero ⟨i, hi⟩
  exact ext fun _ _ => by rw [unitRow_mul_apply, pick_mul_apply, hA.eq_zero hi', zero_apply]

theorem extend_row_basis (h : (pick s * A).IsFullRow) :
    ∃ t, s ⊆ t ∧ (pick t * A).IsFullRow ∧ A.RowLE (pick t * A) := by
  classical
  obtain ⟨r, hr⟩ := A.exists_rows
  let p (t : Finset ι) := s ⊆ t ∧ (pick t * A).IsFullRow
  have hp t : t ∈ r.powerset.filter p ↔ p t := by
    rw [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun ht => hr.indep_subset ht.2
  obtain ⟨t, ht, hm⟩ := (r.powerset.filter p).exists_max_image Finset.card
    ⟨s, (hp _).mpr ⟨by rfl, h⟩⟩
  obtain ⟨hst, ht⟩ := (hp t).mp ht
  refine ⟨t, hst, ht, rowLE_iff_rows.mpr fun i => ?_⟩
  by_contra hi
  have hi' := hm (insert i t) ((hp _).mpr ⟨hst.trans (Finset.subset_insert ..),
    isFullRow_pick_mul_insert ht hi⟩)
  have hit : i ∈ t := by
    by_contra he
    rw [Finset.card_insert_of_notMem he] at hi'
    exact (Nat.not_succ_le_self _ hi')
  exact hi ((rowLE_pick.mpr (cols_unitRow hit)).mul_right A)

theorem isFullRow_of_isEmpty [IsEmpty ι] (A : QMat ι κ) : A.IsFullRow :=
  fun _ _ => ext fun _ j => isEmptyElim j

theorem isFullCol_of_isEmpty [IsEmpty κ] (A : QMat ι κ) : A.IsFullCol :=
  fun _ _ => ext fun i => isEmptyElim i

theorem exists_row_basis (A : QMat ι κ) :
    ∃ s : Finset ι, (pick s * A).IsFullRow ∧ A.RowLE (pick s * A) :=
  let ⟨_, _, h⟩ := extend_row_basis (A := A) (s := ∅) (isFullRow_of_isEmpty _)
  ⟨_, h⟩

theorem extend_col_basis {u : Finset κ} (h : (A * (pick u).adj).IsFullCol) :
    ∃ t, u ⊆ t ∧ (A * (pick t).adj).IsFullCol ∧ A.ColLE (A * (pick t).adj) := by
  have ha := h.adj
  rw [adj_mul, adj_adj] at ha
  obtain ⟨t, ht, hf, he⟩ := extend_row_basis ha
  exact ⟨t, ht,
    by simpa only [adj_mul, adj_adj] using hf.adj,
    by simpa only [adj_mul, adj_adj] using he.adj⟩

theorem exists_col_basis (A : QMat ι κ) :
    ∃ t : Finset κ, (A * (pick t).adj).IsFullCol ∧ A.ColLE (A * (pick t).adj) :=
  let ⟨_, _, h⟩ := extend_col_basis (A := A) (u := ∅) (isFullCol_of_isEmpty _)
  ⟨_, h⟩

end Basis

section Trace

variable {A : QMat ι κ} {B : QMat η κ}

theorem rank_eq_of_rowSpace_eq (h : A.rowSpace = B.rowSpace) : A.rank = B.rank := by
  rw [rank, rank, h]

theorem IsFullRow.finrank_rowSpace (h : A.IsFullRow) :
    Module.finrank ℝ A.rowSpace = 4 * Nat.card ι := by
  have := h.finite
  rw [rowSpace, LinearMap.finrank_range_of_inj h.injective]
  simp [QRow, finrank]

theorem IsFullRow.rank_eq (h : A.IsFullRow) : A.rank = Nat.card ι := by
  rw [rank, h.finrank_rowSpace]; omega

@[simp] theorem finrank_rowSpace (A : QMat ι κ) :
    Module.finrank ℝ A.rowSpace = 4 * A.rank := by
  obtain ⟨s, hf, he⟩ := exists_row_basis A
  have h := rowSpace_eq_iff.mpr ⟨he, mul_rowLE ..⟩
  rw [h, rank_eq_of_rowSpace_eq h, hf.rank_eq, hf.finrank_rowSpace]

@[simp] theorem tr_rowProj (A : QMat ι κ) : A.rowProj.tr = A.rank := by
  obtain ⟨s, hf, he⟩ := exists_row_basis A
  have h := rowSpace_eq_iff.mpr ⟨he, mul_rowLE ..⟩
  rw [rank_eq_of_rowSpace_eq h, hf.rank_eq, rowSpace_eq_iff_proj.mp h, rowProj,
    tr_mul_comm, hf.mul_pinv_self, tr_one]

@[simp] theorem tr_colProj (A : QMat ι κ) : A.colProj.tr = A.rank := by
  rw [colProj, tr_mul_comm, pinv_mul_self, tr_rowProj]

@[simp] theorem rank_adj (A : QMat ι κ) : A.adj.rank = A.rank := by
  apply Nat.cast_injective (R := ℝ)
  rw [← tr_rowProj, rowProj_adj, tr_colProj]

@[simp] theorem finrank_colSpace (A : QMat ι κ) :
    Module.finrank ℝ A.colSpace = 4 * A.rank := by
  have he : A.colSpace = A.adj.rowSpace.map adjLinearEquiv.toLinearMap := by
    ext v
    rw [← colLE_iff_mem, Submodule.mem_map]
    constructor
    · intro h
      exact ⟨v.adj, rowLE_iff_mem.mp h.adj, adj_adj _⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← rowLE_iff_mem] at hw
      change w.adj.ColLE A
      simpa only [adj_adj] using hw.adj
  rw [he, ← (adjLinearEquiv.submoduleMap _).finrank_eq, finrank_rowSpace, rank_adj]

theorem rank_eq_of_colSpace_eq {C : QMat ι δ} (h : A.colSpace = C.colSpace) :
    A.rank = C.rank := by
  have he : 4 * A.rank = 4 * C.rank := by rw [← finrank_colSpace, h, finrank_colSpace]
  omega

theorem tr_of_idem {p : QMat ι ι} (h : p * p = p) : p.tr = p.rank := by
  calc
    _ = (p.rowProj * p).tr := by rw [tr_mul_comm p.rowProj, mul_rowProj]
    _ = _ := by rw [rowProj, mul_assoc, h, pinv_mul_self, tr_rowProj]

end Trace

section Rules

variable {A : QMat ι κ}

@[simp] theorem rank_eq_zero : A.rank = 0 ↔ A = 0 := by
  rw [← rowSpace_eq_bot, ← Submodule.finrank_eq_zero, finrank_rowSpace]
  omega

@[simp] theorem rank_zero : (0 : QMat ι κ).rank = 0 := rank_eq_zero.mpr rfl

theorem IsFullCol.rank_eq (h : A.IsFullCol) : A.rank = Nat.card κ := by
  rw [← rank_adj, h.adj.rank_eq]

@[simp] theorem rank_one [Finite ι] : (1 : QMat ι ι).rank = Nat.card ι :=
  isFullRow_one.rank_eq

@[simp] theorem rank_pick (s : Finset ι) : (pick s).rank = s.card := by
  rw [(isFullRow_pick s).rank_eq]
  simp

theorem rank_select [Finite ι] {f : ι → κ} (hf : Function.Injective f) :
    (select f).rank = Nat.card ι :=
  (isFullRow_select hf).rank_eq

@[simp] theorem rank_diagId (s : Finset ι) : (diagId s).rank = s.card := by
  apply Nat.cast_injective (R := ℝ)
  rw [← tr_rowProj, rowProj_diagId, tr_diagId]

@[simp] theorem rank_pinv (A : QMat ι κ) : A.pinv.rank = A.rank := by
  apply Nat.cast_injective (R := ℝ)
  rw [← tr_rowProj, rowProj_pinv, tr_colProj]

@[simp] theorem rank_neg (A : QMat ι κ) : (-A).rank = A.rank :=
  rank_eq_of_rowSpace_eq (rowSpace_neg _)

theorem rank_smul {x : ℝ} (hx : x ≠ 0) (A : QMat ι κ) : (x • A).rank = A.rank :=
  rank_eq_of_rowSpace_eq (rowSpace_smul hx _)

@[simp] theorem rank_adj_mul_self (A : QMat ι κ) : (A.adj * A).rank = A.rank :=
  rank_eq_of_rowSpace_eq (rowSpace_gram _)

@[simp] theorem rank_mul_adj_self (A : QMat ι κ) : (A * A.adj).rank = A.rank :=
  rank_eq_of_colSpace_eq (colSpace_gram _)

theorem rank_add_le (A B : QMat ι κ) : (A + B).rank ≤ A.rank + B.rank := by
  have h := Submodule.finrank_mono (rowSpace_add_le A B)
  have e := Submodule.finrank_sup_add_finrank_inf_eq A.rowSpace B.rowSpace
  simp only [finrank_rowSpace] at h e
  omega

theorem rank_sub_le (A B : QMat ι κ) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  simpa only [rank_neg] using rank_add_le A (-B)

theorem rank_sum_le {α : Type*} (s : Finset α) (f : α → QMat ι κ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (rank_add_le ..).trans (by omega)

end Rules

section

variable {A : QMat ι κ} {B : QMat η κ}

@[simp] theorem rank_rowProj (A : QMat ι κ) : A.rowProj.rank = A.rank :=
  rank_eq_of_rowSpace_eq (rowSpace_rowProj _)

theorem RowLE.rank_le (h : A.RowLE B) : A.rank ≤ B.rank := by
  have h' := Submodule.finrank_mono h.space_le
  rw [finrank_rowSpace, finrank_rowSpace] at h'
  omega

theorem RowLE.symm_of_rank_le (h : A.RowLE B) (hle : B.rank ≤ A.rank) : B.RowLE A := by
  rw [rowLE_iff_space_le]
  exact (Submodule.eq_of_le_of_finrank_le h.space_le
    (by rw [finrank_rowSpace, finrank_rowSpace]; omega)).ge

theorem rank_le_card_col [Finite κ] (A : QMat ι κ) : A.rank ≤ Nat.card κ :=
  (rowLE_one A).rank_le.trans_eq rank_one

theorem rank_eq_card_col_iff [Finite κ] : A.rank = Nat.card κ ↔ A.IsFullCol :=
  ⟨fun h => ((rowLE_one A).symm_of_rank_le (by rw [rank_one, h])).isFullCol isFullCol_one,
    IsFullCol.rank_eq⟩

theorem Cols.rank_le {s} (h : A.Cols s) : A.rank ≤ s.card :=
  (rowLE_diagId.mpr h).rank_le.trans_eq (rank_diagId _)

theorem rank_row {v : QRow κ} (hv : v ≠ 0) : v.rank = 1 := by
  rw [(isFullRow_row.mpr hv).rank_eq]; simp

theorem rank_row_le_one (v : QRow κ) : v.rank ≤ 1 := by
  obtain rfl | h := eq_or_ne v 0
  · simp
  rw [rank_row h]

variable {C : QMat δ κ}

theorem rank_eq_add_iff_of_rowSpace_eq_sup (he : C.rowSpace = A.rowSpace ⊔ B.rowSpace) :
    C.rank = A.rank + B.rank ↔ Disjoint A.rowSpace B.rowSpace := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A.rowSpace B.rowSpace
  rw [← he, finrank_rowSpace, finrank_rowSpace, finrank_rowSpace] at h
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  omega

end


section

variable {A : QMat κ ι} {B : QMat κ η}

@[simp] theorem rank_colProj (A : QMat κ ι) : A.colProj.rank = A.rank :=
  rank_eq_of_colSpace_eq (colSpace_colProj _)

theorem ColLE.rank_le (h : A.ColLE B) : A.rank ≤ B.rank := by
  have h' := Submodule.finrank_mono h.space_le
  rw [finrank_colSpace, finrank_colSpace] at h'
  omega

theorem ColLE.symm_of_rank_le (h : A.ColLE B) (hle : B.rank ≤ A.rank) : B.ColLE A := by
  rw [colLE_iff_space_le]
  exact (Submodule.eq_of_le_of_finrank_le h.space_le
    (by rw [finrank_colSpace, finrank_colSpace]; omega)).ge

theorem rank_le_card_row [Finite κ] (A : QMat κ ι) : A.rank ≤ Nat.card κ :=
  (colLE_one A).rank_le.trans_eq rank_one

theorem rank_eq_card_row_iff [Finite κ] : A.rank = Nat.card κ ↔ A.IsFullRow :=
  ⟨fun h => ((colLE_one A).symm_of_rank_le (by rw [rank_one, h])).isFullRow isFullRow_one,
    IsFullRow.rank_eq⟩

theorem Rows.rank_le {s} (h : A.Rows s) : A.rank ≤ s.card :=
  (colLE_diagId.mpr h).rank_le.trans_eq (rank_diagId _)

theorem rank_col {v : QCol κ} (hv : v ≠ 0) : v.rank = 1 := by
  rw [(isFullCol_col.mpr hv).rank_eq]; simp

theorem rank_col_le_one (v : QCol κ) : v.rank ≤ 1 := by
  obtain rfl | h := eq_or_ne v 0
  · simp
  rw [rank_col h]

variable {C : QMat κ δ}

theorem rank_eq_add_iff_of_colSpace_eq_sup (he : C.colSpace = A.colSpace ⊔ B.colSpace) :
    C.rank = A.rank + B.rank ↔ Disjoint A.colSpace B.colSpace := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A.colSpace B.colSpace
  rw [← he, finrank_colSpace, finrank_colSpace, finrank_colSpace] at h
  rw [disjoint_iff, ← Submodule.finrank_eq_zero]
  omega

end


section Products

theorem rank_mul_le_left (A : QMat ι κ) (B : QMat κ η) :
    (A * B).rank ≤ A.rank :=
  (mul_colLE ..).rank_le

theorem rank_mul_le_right (A : QMat ι κ) (B : QMat κ η) :
    (A * B).rank ≤ B.rank :=
  (mul_rowLE ..).rank_le

variable {A : QMat ι κ} {B : QMat κ η}

theorem IsFullRow.rank_mul (h : B.IsFullRow) (A : QMat ι κ) :
    (A * B).rank = A.rank :=
  rank_eq_of_colSpace_eq (colSpace_mul_of_isFullRow h _)

theorem IsFullCol.rank_mul (h : A.IsFullCol) (B : QMat κ η) :
    (A * B).rank = B.rank :=
  rank_eq_of_rowSpace_eq (rowSpace_mul_of_isFullCol h _)

theorem rank_mul_eq_right_iff : (A * B).rank = B.rank ↔ B.RowLE (A * B) :=
  ⟨fun h => (mul_rowLE ..).symm_of_rank_le h.ge,
    fun h => le_antisymm (rank_mul_le_right ..) h.rank_le⟩

theorem rank_mul_eq_left_iff : (A * B).rank = A.rank ↔ A.ColLE (A * B) :=
  ⟨fun h => (mul_colLE ..).symm_of_rank_le h.ge,
    fun h => le_antisymm (rank_mul_le_left ..) h.rank_le⟩

end Products

section Selection

variable {A : QMat ι κ}

theorem rank_eq_card_of_row_basis {s : Finset ι} (hf : (pick s * A).IsFullRow)
    (he : A.RowLE (pick s * A)) : A.rank = s.card := by
  rw [← rank_mul_eq_right_iff.mpr he, hf.rank_eq]
  simp

theorem rank_eq_card_of_col_basis {t : Finset κ} (hf : (A * (pick t).adj).IsFullCol)
    (he : A.ColLE (A * (pick t).adj)) : A.rank = t.card := by
  rw [← rank_mul_eq_left_iff.mpr he, hf.rank_eq]
  simp

variable [Finite η]

theorem exists_select_row (h : Nat.card η ≤ A.rank) :
    ∃ f : η ↪ ι, (select f * A).IsFullRow := by
  let := Fintype.ofFinite η
  obtain ⟨s, hf, he⟩ := exists_row_basis A
  obtain ⟨f⟩ : Nonempty (η ↪ s) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa [Nat.card_eq_fintype_card, rank_eq_card_of_row_basis hf he] using h)
  refine ⟨⟨Subtype.val ∘ f, Subtype.val_injective.comp f.injective⟩, ?_⟩
  change (select (Subtype.val ∘ f) * A).IsFullRow
  rw [← select_mul, mul_assoc]
  exact (isFullRow_select f.injective).mul hf

theorem exists_select_col (h : Nat.card η ≤ A.rank) :
    ∃ f : η ↪ κ, (A * (select f).adj).IsFullCol :=
  let ⟨f, hf⟩ := exists_select_row (A := A.adj) (η := η) (by rwa [rank_adj])
  ⟨f, by simpa only [adj_mul, adj_adj] using hf.adj⟩

theorem exists_select_row_basis (h : A.rank = Nat.card η) :
    ∃ f : η ↪ ι, (select f * A).IsFullRow ∧ A.RowLE (select f * A) :=
  let ⟨f, hf⟩ := exists_select_row h.ge
  ⟨f, hf, rank_mul_eq_right_iff.mp (hf.rank_eq.trans h.symm)⟩

theorem exists_select_col_basis (h : A.rank = Nat.card η) :
    ∃ f : η ↪ κ, (A * (select f).adj).IsFullCol ∧ A.ColLE (A * (select f).adj) :=
  let ⟨f, hf⟩ := exists_select_col h.ge
  ⟨f, hf, rank_mul_eq_left_iff.mp (hf.rank_eq.trans h.symm)⟩

theorem exists_select_minor (h : Nat.card η ≤ A.rank) :
    ∃ f : η ↪ ι, ∃ g : η ↪ κ, (select f * A * (select g).adj).IsFullCol :=
  let ⟨f, hf⟩ := exists_select_row h
  ⟨f, exists_select_col hf.rank_eq.ge⟩

end Selection

end OAI.NumberTheory.BSD.RADCOM.QMat
