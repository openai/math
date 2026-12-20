module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Dimension
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock

/-! Rank of block matrices. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ η δ : Type}

section Stack

variable {A : QMat ι κ} {B : QMat η κ} {C : QMat δ κ}

theorem rowSpace_vcat (A : QMat ι κ) (B : QMat η κ) :
    (vcat A B).rowSpace = A.rowSpace ⊔ B.rowSpace := by
  ext v
  simp only [Submodule.mem_sup, mem_rowSpace]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.left, rfl⟩, _, ⟨x.right, rfl⟩, by rw [mul_split x, top_vcat, bot_vcat]⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨hcat x y, hcat_mul_vcat ..⟩

@[simp] theorem vcat_rowLE :
    (vcat A B).RowLE C ↔ A.RowLE C ∧ B.RowLE C := by
  simp only [rowLE_iff_space_le, rowSpace_vcat, sup_le_iff]

theorem RowLE.vcat (ha : A.RowLE C) (hb : B.RowLE C) :
    (vcat A B).RowLE C := vcat_rowLE.mpr ⟨ha, hb⟩

@[simp] theorem rowLE_vcat_left (A : QMat ι κ) (B : QMat η κ) :
    A.RowLE (vcat A B) := (vcat_rowLE.mp (.refl _)).1

@[simp] theorem rowLE_vcat_right (A : QMat ι κ) (B : QMat η κ) :
    B.RowLE (vcat A B) := (vcat_rowLE.mp (.refl _)).2

theorem rowLE_vcat_iff :
    C.RowLE (vcat A B) ↔ ∃ (X : QMat δ ι) (Y : QMat δ η), C = X * A + Y * B := by
  constructor
  · rintro ⟨Z,rfl⟩
    exact ⟨Z.left, Z.right, by rw [mul_split, top_vcat, bot_vcat]⟩
  · rintro ⟨X,Y,rfl⟩
    exact ⟨hcat X Y, (hcat_mul_vcat ..).symm⟩

theorem rowLE_vcat_iff_add :
    C.RowLE (vcat A B) ↔ ∃ X Y : QMat δ κ, X.RowLE A ∧ Y.RowLE B ∧ C = X + Y := by
  rw [rowLE_vcat_iff]
  constructor
  · rintro ⟨X,Y,rfl⟩
    exact ⟨_, _, ⟨X,rfl⟩, ⟨Y,rfl⟩, rfl⟩
  · rintro ⟨_,_,⟨X,rfl⟩,⟨Y,rfl⟩,rfl⟩
    exact ⟨X,Y,rfl⟩

theorem rank_vcat_eq_add :
    (vcat A B).rank = A.rank + B.rank ↔ Disjoint A.rowSpace B.rowSpace :=
  rank_eq_add_iff_of_rowSpace_eq_sup (rowSpace_vcat A B)

theorem rank_vcat_le (A : QMat ι κ) (B : QMat η κ) :
    (vcat A B).rank ≤ A.rank + B.rank := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A.rowSpace B.rowSpace
  rw [← rowSpace_vcat, finrank_rowSpace, finrank_rowSpace, finrank_rowSpace] at h
  omega

theorem rank_vcat_eq_left :
    (vcat A B).rank = A.rank ↔ B.RowLE A := by
  refine ⟨fun h => (rowLE_vcat_right _ _).trans
    ((rowLE_vcat_left _ _).symm_of_rank_le h.le), ?_⟩
  exact fun h => le_antisymm ((RowLE.refl _).vcat h).rank_le (rowLE_vcat_left _ _).rank_le

theorem rank_vcat_eq_right :
    (vcat A B).rank = B.rank ↔ A.RowLE B := by
  refine ⟨fun h => (rowLE_vcat_left _ _).trans
    ((rowLE_vcat_right _ _).symm_of_rank_le h.le), ?_⟩
  exact fun h => le_antisymm (h.vcat (.refl _)).rank_le (rowLE_vcat_right _ _).rank_le

@[simp] theorem isFullRow_vcat :
    (vcat A B).IsFullRow ↔ A.IsFullRow ∧ B.IsFullRow ∧ Disjoint A.rowSpace B.rowSpace := by
  constructor
  · intro h
    have := h.finite
    have : Finite ι := Finite.of_injective (Sum.inl : ι → ι ⊕ η) Sum.inl_injective
    have : Finite η := Finite.of_injective (Sum.inr : η → ι ⊕ η) Sum.inr_injective
    rw [← rank_eq_card_row_iff, ← rank_eq_card_row_iff, ← rank_vcat_eq_add]
    have hr := h.rank_eq
    rw [Nat.card_sum] at hr
    have ha := A.rank_le_card_row
    have hb := B.rank_le_card_row
    have hv := rank_vcat_le A B
    omega
  · rintro ⟨ha,hb,hd⟩
    have := ha.finite
    have := hb.finite
    rw [← rank_eq_card_row_iff, rank_vcat_eq_add.mpr hd, ha.rank_eq, hb.rank_eq, Nat.card_sum]

theorem IsFullRow.vcat (ha : A.IsFullRow) (hb : B.IsFullRow)
    (hd : Disjoint A.rowSpace B.rowSpace) : (vcat A B).IsFullRow :=
  isFullRow_vcat.mpr ⟨ha,hb,hd⟩

variable {M : QMat (ι ⊕ η) κ}

theorem rowSpace_split (M : QMat (ι ⊕ η) κ) :
    M.rowSpace = M.top.rowSpace ⊔ M.bot.rowSpace := by
  rw [← rowSpace_vcat, vcat_top_bot]

@[simp] theorem top_rowLE (M : QMat (ι ⊕ η) κ) : M.top.RowLE M := by
  simpa using rowLE_vcat_left M.top M.bot

@[simp] theorem bot_rowLE (M : QMat (ι ⊕ η) κ) : M.bot.RowLE M := by
  simpa using rowLE_vcat_right M.top M.bot

theorem RowLE.top (h : M.RowLE C) : M.top.RowLE C := (top_rowLE _).trans h

theorem RowLE.bot (h : M.RowLE C) : M.bot.RowLE C := (bot_rowLE _).trans h

theorem rank_top_le (M : QMat (ι ⊕ η) κ) : M.top.rank ≤ M.rank := (top_rowLE _).rank_le

theorem rank_bot_le (M : QMat (ι ⊕ η) κ) : M.bot.rank ≤ M.rank := (bot_rowLE _).rank_le

theorem isFullRow_split :
    M.IsFullRow ↔ M.top.IsFullRow ∧ M.bot.IsFullRow ∧ Disjoint M.top.rowSpace M.bot.rowSpace := by
  rw [← isFullRow_vcat, vcat_top_bot]

theorem IsFullRow.top (h : M.IsFullRow) : M.top.IsFullRow := (isFullRow_split.mp h).1

theorem IsFullRow.bot (h : M.IsFullRow) : M.bot.IsFullRow := (isFullRow_split.mp h).2.1

variable {N : QMat (ι ⊕ η) δ}

theorem ColLE.top (h : M.ColLE N) : M.top.ColLE N.top := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X, top_mul ..⟩

theorem ColLE.bot (h : M.ColLE N) : M.bot.ColLE N.bot := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X, bot_mul ..⟩

end Stack

section Stack

variable {A : QMat κ ι} {B : QMat κ η} {C : QMat κ δ}

theorem colSpace_hcat (A : QMat κ ι) (B : QMat κ η) :
    (hcat A B).colSpace = A.colSpace ⊔ B.colSpace := by
  ext v
  simp only [Submodule.mem_sup, mem_colSpace]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.top, rfl⟩, _, ⟨x.bot, rfl⟩, by rw [mul_split _ x, left_hcat, right_hcat]⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨vcat x y, hcat_mul_vcat ..⟩

@[simp] theorem hcat_colLE :
    (hcat A B).ColLE C ↔ A.ColLE C ∧ B.ColLE C := by
  simp only [colLE_iff_space_le, colSpace_hcat, sup_le_iff]

theorem ColLE.hcat (ha : A.ColLE C) (hb : B.ColLE C) :
    (hcat A B).ColLE C := hcat_colLE.mpr ⟨ha, hb⟩

@[simp] theorem colLE_hcat_left (A : QMat κ ι) (B : QMat κ η) :
    A.ColLE (hcat A B) := (hcat_colLE.mp (.refl _)).1

@[simp] theorem colLE_hcat_right (A : QMat κ ι) (B : QMat κ η) :
    B.ColLE (hcat A B) := (hcat_colLE.mp (.refl _)).2

theorem colLE_hcat_iff :
    C.ColLE (hcat A B) ↔ ∃ (X : QMat ι δ) (Y : QMat η δ), C = A * X + B * Y := by
  constructor
  · rintro ⟨Z,rfl⟩
    exact ⟨Z.top, Z.bot, by rw [mul_split, left_hcat, right_hcat]⟩
  · rintro ⟨X,Y,rfl⟩
    exact ⟨vcat X Y, (hcat_mul_vcat ..).symm⟩

theorem colLE_hcat_iff_add :
    C.ColLE (hcat A B) ↔ ∃ X Y : QMat κ δ, X.ColLE A ∧ Y.ColLE B ∧ C = X + Y := by
  rw [colLE_hcat_iff]
  constructor
  · rintro ⟨X,Y,rfl⟩
    exact ⟨_, _, ⟨X,rfl⟩, ⟨Y,rfl⟩, rfl⟩
  · rintro ⟨_,_,⟨X,rfl⟩,⟨Y,rfl⟩,rfl⟩
    exact ⟨X,Y,rfl⟩

theorem rank_hcat_eq_add :
    (hcat A B).rank = A.rank + B.rank ↔ Disjoint A.colSpace B.colSpace :=
  rank_eq_add_iff_of_colSpace_eq_sup (colSpace_hcat A B)

theorem rank_hcat_le (A : QMat κ ι) (B : QMat κ η) :
    (hcat A B).rank ≤ A.rank + B.rank := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A.colSpace B.colSpace
  rw [← colSpace_hcat, finrank_colSpace, finrank_colSpace, finrank_colSpace] at h
  omega

theorem rank_hcat_eq_left :
    (hcat A B).rank = A.rank ↔ B.ColLE A := by
  refine ⟨fun h => (colLE_hcat_right _ _).trans
    ((colLE_hcat_left _ _).symm_of_rank_le h.le), ?_⟩
  exact fun h => le_antisymm ((ColLE.refl _).hcat h).rank_le (colLE_hcat_left _ _).rank_le

theorem rank_hcat_eq_right :
    (hcat A B).rank = B.rank ↔ A.ColLE B := by
  refine ⟨fun h => (colLE_hcat_left _ _).trans
    ((colLE_hcat_right _ _).symm_of_rank_le h.le), ?_⟩
  exact fun h => le_antisymm (h.hcat (.refl _)).rank_le (colLE_hcat_right _ _).rank_le

@[simp] theorem isFullCol_hcat :
    (hcat A B).IsFullCol ↔ A.IsFullCol ∧ B.IsFullCol ∧ Disjoint A.colSpace B.colSpace := by
  constructor
  · intro h
    have := h.finite
    have : Finite ι := Finite.of_injective (Sum.inl : ι → ι ⊕ η) Sum.inl_injective
    have : Finite η := Finite.of_injective (Sum.inr : η → ι ⊕ η) Sum.inr_injective
    rw [← rank_eq_card_col_iff, ← rank_eq_card_col_iff, ← rank_hcat_eq_add]
    have hr := h.rank_eq
    rw [Nat.card_sum] at hr
    have ha := A.rank_le_card_col
    have hb := B.rank_le_card_col
    have hv := rank_hcat_le A B
    omega
  · rintro ⟨ha,hb,hd⟩
    have := ha.finite
    have := hb.finite
    rw [← rank_eq_card_col_iff, rank_hcat_eq_add.mpr hd, ha.rank_eq, hb.rank_eq, Nat.card_sum]

theorem IsFullCol.hcat (ha : A.IsFullCol) (hb : B.IsFullCol)
    (hd : Disjoint A.colSpace B.colSpace) : (hcat A B).IsFullCol :=
  isFullCol_hcat.mpr ⟨ha,hb,hd⟩

variable {M : QMat κ (ι ⊕ η)}

theorem colSpace_split (M : QMat κ (ι ⊕ η)) :
    M.colSpace = M.left.colSpace ⊔ M.right.colSpace := by
  rw [← colSpace_hcat, hcat_left_right]

@[simp] theorem left_colLE (M : QMat κ (ι ⊕ η)) : M.left.ColLE M := by
  simpa using colLE_hcat_left M.left M.right

@[simp] theorem right_colLE (M : QMat κ (ι ⊕ η)) : M.right.ColLE M := by
  simpa using colLE_hcat_right M.left M.right

theorem ColLE.left (h : M.ColLE C) : M.left.ColLE C := (left_colLE _).trans h

theorem ColLE.right (h : M.ColLE C) : M.right.ColLE C := (right_colLE _).trans h

theorem rank_left_le (M : QMat κ (ι ⊕ η)) : M.left.rank ≤ M.rank := (left_colLE _).rank_le

theorem rank_right_le (M : QMat κ (ι ⊕ η)) : M.right.rank ≤ M.rank := (right_colLE _).rank_le

theorem isFullCol_split :
    M.IsFullCol ↔ M.left.IsFullCol ∧ M.right.IsFullCol ∧ Disjoint M.left.colSpace M.right.colSpace := by
  rw [← isFullCol_hcat, hcat_left_right]

theorem IsFullCol.left (h : M.IsFullCol) : M.left.IsFullCol := (isFullCol_split.mp h).1

theorem IsFullCol.right (h : M.IsFullCol) : M.right.IsFullCol := (isFullCol_split.mp h).2.1

variable {N : QMat δ (ι ⊕ η)}

theorem RowLE.left (h : M.RowLE N) : M.left.RowLE N.left := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X, left_mul ..⟩

theorem RowLE.right (h : M.RowLE N) : M.right.RowLE N.right := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X, right_mul ..⟩

end Stack

section BlockDiag

variable (A : QMat ι κ) (D : QMat η δ)

@[simp] theorem pinv_block_zero :
    (block A 0 0 D).pinv = block A.pinv 0 0 D.pinv := by
  apply IsPinv.pinv_eq
  constructor
  · hblock; simp
  · hblock; simp
  · hblock; rw [mul_pinv_self, mul_pinv_self]; simp
  · hblock; rw [pinv_mul_self, pinv_mul_self]; simp

@[simp] theorem rowProj_block_zero :
    (block A 0 0 D).rowProj = block A.rowProj 0 0 D.rowProj := by
  unfold rowProj
  rw [pinv_block_zero]
  hblock

@[simp] theorem colProj_block_zero :
    (block A 0 0 D).colProj = block A.colProj 0 0 D.colProj := by
  unfold colProj
  rw [pinv_block_zero]
  hblock

@[simp] theorem rank_block_zero :
    (block A 0 0 D).rank = A.rank + D.rank := by
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, ← tr_rowProj, rowProj_block_zero, tr_split]
  simp

variable {A D} {σ : Type}

@[simp] theorem rowLE_block_zero {X : QMat σ (κ ⊕ δ)} :
    X.RowLE (block A 0 0 D) ↔ X.left.RowLE A ∧ X.right.RowLE D := by
  simp only [rowLE_iff_mul_rowProj, rowProj_block_zero]
  hblock

@[simp] theorem colLE_block_zero {X : QMat (ι ⊕ η) σ} :
    X.ColLE (block A 0 0 D) ↔ X.top.ColLE A ∧ X.bot.ColLE D := by
  simp only [colLE_iff_colProj_mul, colProj_block_zero]
  hblock

private theorem isFullRow_block_zero_aux [Finite ι] [Finite η] :
    (block A 0 0 D).IsFullRow ↔ A.IsFullRow ∧ D.IsFullRow := by
  simp only [← colProj_eq_one, colProj_block_zero]
  hblock

@[simp] theorem isFullRow_block_zero :
    (block A 0 0 D).IsFullRow ↔ A.IsFullRow ∧ D.IsFullRow := by
  constructor
  · intro h
    have := h.top.finite
    have := h.bot.finite
    exact isFullRow_block_zero_aux.mp h
  · rintro ⟨ha, hd⟩
    have := ha.finite
    have := hd.finite
    exact isFullRow_block_zero_aux.mpr ⟨ha, hd⟩

@[simp] theorem isFullCol_block_zero :
    (block A 0 0 D).IsFullCol ↔ A.IsFullCol ∧ D.IsFullCol := by
  rw [← isFullRow_adj]
  simp

end BlockDiag



section Disjoint

variable {A : QMat ι κ} {B : QMat η κ}

theorem colProj_vcat (h : Disjoint A.rowSpace B.rowSpace) :
    (vcat A B).colProj = block A.colProj 0 0 B.colProj := by
  rw [← colProj_block_zero, colProj_eq_iff]
  have hle : (vcat A B).ColLE (block A 0 0 B) := by simp
  exact ⟨hle, hle.symm_of_rank_le (by rw [rank_block_zero, rank_vcat_eq_add.mpr h])⟩

theorem colLE_vcat {X : QMat (ι ⊕ η) δ} (h : Disjoint A.rowSpace B.rowSpace) :
    X.ColLE (vcat A B) ↔ X.top.ColLE A ∧ X.bot.ColLE B := by
  rw [colLE_iff_colProj_mul, colProj_vcat h, ← colProj_block_zero,
    ← colLE_iff_colProj_mul, colLE_block_zero]

theorem disjoint_rowSpace_iff :
    Disjoint A.rowSpace B.rowSpace ↔ ∀ v : QRow κ, v.RowLE A → v.RowLE B → v = 0 := by
  simp only [rowLE_iff_mem, Submodule.disjoint_def]

theorem eq_zero_of_disjoint_rowSpace {X : QMat δ κ} (h : Disjoint A.rowSpace B.rowSpace)
    (ha : X.RowLE A) (hb : X.RowLE B) : X = 0 :=
  rowSpace_eq_bot.mp (le_bot_iff.mp (h ha.space_le hb.space_le))

theorem disjoint_rowSpace_iff_split :
    Disjoint A.rowSpace B.rowSpace ↔ ∃ T : QMat κ κ, A * T = A ∧ B * T = 0 := by
  constructor
  · intro h
    have hl : (vcat A 0).ColLE (vcat A B) := by rw [colLE_vcat h]; simp
    obtain ⟨T, he⟩ := hl
    refine ⟨T, ?_⟩
    rw [eq_iff_top_bot, top_mul, bot_mul, top_vcat, top_vcat, bot_vcat, bot_vcat] at he
    exact ⟨he.1.symm, he.2.symm⟩
  · rintro ⟨T,ha,hb⟩
    rw [disjoint_rowSpace_iff]
    intro v hv hv'
    have he := hv'.mul_eq_zero hb
    obtain ⟨x,rfl⟩ := hv
    rwa [mul_assoc, ha] at he

theorem Cols.disjoint_rowSpace {s t : Finset κ} (ha : A.Cols s) (hb : B.Cols t)
    (h : Disjoint s t) : Disjoint A.rowSpace B.rowSpace := by
  classical
  refine disjoint_rowSpace_iff_split.mpr ⟨diagId s, ha.mul_diagId, ?_⟩
  rw [← hb.mul_diagId, mul_assoc, diagId_mul_diagId, Finset.disjoint_iff_inter_eq_empty.mp h.symm,
    diagId_empty, mul_zero]

theorem disjoint_rowSpace_row {v : QRow κ} :
    Disjoint v.rowSpace A.rowSpace ↔ v.RowLE A → v = 0 := by
  rw [disjoint_rowSpace_iff]
  refine ⟨fun h => h _ (.refl _), ?_⟩
  intro h w hw hw'
  by_contra hw0
  have hle : v.rank ≤ w.rank := by rw [rank_row hw0]; exact rank_row_le_one _
  have hz := h ((hw.symm_of_rank_le hle).trans hw')
  rw [hz, rowLE_zero] at hw
  contradiction

theorem isFullRow_vcat_row_iff {v : QRow κ} :
    (vcat A v).IsFullRow ↔ A.IsFullRow ∧ ¬v.RowLE A := by
  rw [isFullRow_vcat, isFullRow_row, disjoint_comm, disjoint_rowSpace_row]
  constructor
  · grind
  · rintro ⟨ha,hv⟩
    exact ⟨ha, fun he => hv (he ▸ zero_rowLE _), fun hl => (hv hl).elim⟩

variable {C : QMat ι κ}

theorem colLE_add_left (h : Disjoint A.rowSpace C.rowSpace) : A.ColLE (A + C) := by
  obtain ⟨T,ha,hc⟩ := disjoint_rowSpace_iff_split.mp h
  exact ⟨T, by rw [add_mul, ha, hc, add_zero]⟩

theorem colSpace_add (h : Disjoint A.rowSpace C.rowSpace) :
    (A+C).colSpace = A.colSpace ⊔ C.colSpace := by
  refine le_antisymm (colSpace_add_le _ _) (sup_le (colLE_add_left h).space_le ?_)
  rw [add_comm]
  exact (colLE_add_left h.symm).space_le

theorem disjoint_rowSpace_of_rank_add_eq (h : (A+C).rank = A.rank + C.rank) :
    Disjoint A.rowSpace C.rowSpace := by
  refine rank_vcat_eq_add.mp (le_antisymm (rank_vcat_le ..) ?_)
  rw [← h]
  exact ((rowLE_vcat_left _ _).add (rowLE_vcat_right _ _)).rank_le

end Disjoint


section Disjoint

variable {A : QMat κ ι} {B : QMat κ η}

theorem rowProj_hcat (h : Disjoint A.colSpace B.colSpace) :
    (hcat A B).rowProj = block A.rowProj 0 0 B.rowProj := by
  rw [← rowProj_block_zero, rowProj_eq_iff]
  have hle : (hcat A B).RowLE (block A 0 0 B) := by simp
  exact ⟨hle, hle.symm_of_rank_le (by rw [rank_block_zero, rank_hcat_eq_add.mpr h])⟩

theorem rowLE_hcat {X : QMat δ (ι ⊕ η)} (h : Disjoint A.colSpace B.colSpace) :
    X.RowLE (hcat A B) ↔ X.left.RowLE A ∧ X.right.RowLE B := by
  rw [rowLE_iff_mul_rowProj, rowProj_hcat h, ← rowProj_block_zero,
    ← rowLE_iff_mul_rowProj, rowLE_block_zero]

theorem disjoint_colSpace_iff :
    Disjoint A.colSpace B.colSpace ↔ ∀ v : QCol κ, v.ColLE A → v.ColLE B → v = 0 := by
  simp only [colLE_iff_mem, Submodule.disjoint_def]

theorem eq_zero_of_disjoint_colSpace {X : QMat κ δ} (h : Disjoint A.colSpace B.colSpace)
    (ha : X.ColLE A) (hb : X.ColLE B) : X = 0 :=
  colSpace_eq_bot.mp (le_bot_iff.mp (h ha.space_le hb.space_le))

theorem disjoint_colSpace_iff_split :
    Disjoint A.colSpace B.colSpace ↔ ∃ T : QMat κ κ, T * A = A ∧ T * B = 0 := by
  constructor
  · intro h
    have hl : (hcat A 0).RowLE (hcat A B) := by rw [rowLE_hcat h]; simp
    obtain ⟨T, he⟩ := hl
    refine ⟨T, ?_⟩
    rw [eq_iff_left_right, left_mul, right_mul, left_hcat, left_hcat, right_hcat, right_hcat] at he
    exact ⟨he.1.symm, he.2.symm⟩
  · rintro ⟨T,ha,hb⟩
    rw [disjoint_colSpace_iff]
    intro v hv hv'
    have he := hv'.mul_eq_zero hb
    obtain ⟨x,rfl⟩ := hv
    rwa [← mul_assoc, ha] at he

theorem Rows.disjoint_colSpace {s t : Finset κ} (ha : A.Rows s) (hb : B.Rows t)
    (h : Disjoint s t) : Disjoint A.colSpace B.colSpace := by
  classical
  refine disjoint_colSpace_iff_split.mpr ⟨diagId s, ha.diagId_mul, ?_⟩
  rw [← hb.diagId_mul, ← mul_assoc, diagId_mul_diagId, Finset.disjoint_iff_inter_eq_empty.mp h,
    diagId_empty, zero_mul]

theorem disjoint_colSpace_col {v : QCol κ} :
    Disjoint v.colSpace A.colSpace ↔ v.ColLE A → v = 0 := by
  rw [disjoint_colSpace_iff]
  refine ⟨fun h => h _ (.refl _), ?_⟩
  intro h w hw hw'
  by_contra hw0
  have hle : v.rank ≤ w.rank := by rw [rank_col hw0]; exact rank_col_le_one _
  have hz := h ((hw.symm_of_rank_le hle).trans hw')
  rw [hz, colLE_zero] at hw
  contradiction

theorem isFullCol_hcat_col_iff {v : QCol κ} :
    (hcat A v).IsFullCol ↔ A.IsFullCol ∧ ¬v.ColLE A := by
  rw [isFullCol_hcat, isFullCol_col, disjoint_comm, disjoint_colSpace_col]
  constructor
  · grind
  · rintro ⟨ha,hv⟩
    exact ⟨ha, fun he => hv (he ▸ zero_colLE _), fun hl => (hv hl).elim⟩

variable {C : QMat κ ι}

theorem rowLE_add_left (h : Disjoint A.colSpace C.colSpace) : A.RowLE (A + C) := by
  obtain ⟨T,ha,hc⟩ := disjoint_colSpace_iff_split.mp h
  exact ⟨T, by rw [mul_add, ha, hc, add_zero]⟩

theorem rowSpace_add (h : Disjoint A.colSpace C.colSpace) :
    (A+C).rowSpace = A.rowSpace ⊔ C.rowSpace := by
  refine le_antisymm (rowSpace_add_le _ _) (sup_le (rowLE_add_left h).space_le ?_)
  rw [add_comm]
  exact (rowLE_add_left h.symm).space_le

theorem disjoint_colSpace_of_rank_add_eq (h : (A+C).rank = A.rank + C.rank) :
    Disjoint A.colSpace C.colSpace := by
  refine rank_hcat_eq_add.mp (le_antisymm (rank_hcat_le ..) ?_)
  rw [← h]
  exact ((colLE_hcat_left _ _).add (colLE_hcat_right _ _)).rank_le

end Disjoint

@[simp] theorem disjoint_colSpace_adj_adj {A : QMat ι κ} {B : QMat η κ} :
    Disjoint A.adj.colSpace B.adj.colSpace ↔ Disjoint A.rowSpace B.rowSpace := by
  rw [← rank_hcat_eq_add, ← adj_vcat, rank_adj, rank_adj, rank_adj, rank_vcat_eq_add]

@[simp] theorem disjoint_rowSpace_adj_adj {A : QMat κ ι} {B : QMat κ η} :
    Disjoint A.adj.rowSpace B.adj.rowSpace ↔ Disjoint A.colSpace B.colSpace := by
  rw [← disjoint_colSpace_adj_adj, adj_adj, adj_adj]

theorem rank_add_eq {A B : QMat ι κ} :
    (A+B).rank = A.rank + B.rank ↔
      Disjoint A.rowSpace B.rowSpace ∧ Disjoint A.colSpace B.colSpace :=
  ⟨fun h => ⟨disjoint_rowSpace_of_rank_add_eq h, disjoint_colSpace_of_rank_add_eq h⟩,
    fun ⟨hr,hc⟩ => (rank_eq_add_iff_of_rowSpace_eq_sup (rowSpace_add hc)).mpr hr⟩

end OAI.NumberTheory.BSD.RADCOM.QMat
