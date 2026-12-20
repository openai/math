module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Basic

/-!
# Row and column spaces

Elementary API, especially for `RowLE` (containment via factorization) and its
column version `ColLE`; characterizations in terms of kernels and of projections.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ η δ : Type}

section

variable {A A' : QMat ι κ} {B : QMat η κ} {C : QMat δ κ}

theorem RowLE.mul_rowProj (h : A.RowLE B) : A * B.rowProj = A := by
  obtain ⟨X, rfl⟩ := h
  rw [mul_assoc, QMat.mul_rowProj]

theorem rowLE_iff_mul_rowProj : A.RowLE B ↔ A * B.rowProj = A :=
  ⟨RowLE.mul_rowProj, fun h => ⟨A * B.pinv, by rw [mul_assoc]; exact h.symm⟩⟩

theorem RowLE.factor (h : A.RowLE B) : A * B.pinv * B = A := by
  rw [mul_assoc]; exact h.mul_rowProj

@[simp] theorem mul_rowLE (X : QMat ι η) (B : QMat η κ) : (X * B).RowLE B := ⟨X, rfl⟩

@[simp, refl] theorem RowLE.refl (A : QMat ι κ) : A.RowLE A :=
  rowLE_iff_mul_rowProj.mpr (QMat.mul_rowProj _)

theorem RowLE.trans (h : A.RowLE B) (h' : B.RowLE C) : A.RowLE C := by
  obtain ⟨X, rfl⟩ := h
  obtain ⟨Y, rfl⟩ := h'
  exact ⟨X * Y, by rw [mul_assoc]⟩

theorem RowLE.mul_left (h : A.RowLE B) (X : QMat δ ι) : (X * A).RowLE B :=
  (mul_rowLE X A).trans h

theorem RowLE.mul_right (h : A.RowLE B) (X : QMat κ δ) : (A * X).RowLE (B * X) := by
  obtain ⟨Y, rfl⟩ := h
  exact ⟨Y, by rw [mul_assoc]⟩

theorem RowLE.adj (h : A.RowLE B) : A.adj.ColLE B.adj := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X.adj, by rw [adj_mul]⟩

theorem RowLE.add (h : A.RowLE B) (h' : A'.RowLE B) : (A + A').RowLE B := by
  rw [rowLE_iff_mul_rowProj, add_mul, h.mul_rowProj, h'.mul_rowProj]

theorem RowLE.sub (h : A.RowLE B) (h' : A'.RowLE B) : (A - A').RowLE B := by
  rw [rowLE_iff_mul_rowProj, sub_mul, h.mul_rowProj, h'.mul_rowProj]

theorem RowLE.neg (h : A.RowLE B) : (-A).RowLE B := by
  rw [rowLE_iff_mul_rowProj, neg_mul, h.mul_rowProj]

theorem RowLE.smul (h : A.RowLE B) (x : ℝ) : (x • A).RowLE B := by
  rw [rowLE_iff_mul_rowProj, smul_mul, h.mul_rowProj]

@[simp] theorem zero_rowLE (B : QMat η κ) : (0 : QMat ι κ).RowLE B := by
  rw [rowLE_iff_mul_rowProj, zero_mul]

@[simp] theorem rowLE_zero : A.RowLE (0 : QMat η κ) ↔ A = 0 := by
  rw [rowLE_iff_mul_rowProj, rowProj_zero, mul_zero, eq_comm]

@[simp] theorem rowLE_one [Finite κ] (A : QMat ι κ) : A.RowLE (1 : QMat κ κ) := by
  rw [rowLE_iff_mul_rowProj, rowProj_one, mul_one]

theorem sum_rowLE {α : Type*} {s : Finset α} {f : α → QMat ι κ}
    (h : ∀ i ∈ s, (f i).RowLE B) : (∑ i ∈ s, f i).RowLE B := by
  rw [rowLE_iff_mul_rowProj, sum_mul]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).mul_rowProj)

theorem RowLE.mul_eq (h : A.RowLE B) {X Y : QMat κ δ} (he : B * X = B * Y) :
    A * X = A * Y := by
  obtain ⟨Z, rfl⟩ := h
  rw [mul_assoc, mul_assoc, he]

theorem RowLE.mul_eq_zero (h : A.RowLE B) {X : QMat κ δ} (he : B * X = 0) :
    A * X = 0 := by
  obtain ⟨Z, rfl⟩ := h
  rw [mul_assoc, he, mul_zero]

theorem RowLE.cols (h : A.RowLE B) {s} (hb : B.Cols s) : A.Cols s := by
  obtain ⟨Z, rfl⟩ := h
  exact hb.mul _

@[simp] theorem rowLE_diagId {s} : A.RowLE (diagId s) ↔ A.Cols s := by
  rw [rowLE_iff_mul_rowProj, rowProj_diagId, mul_diagId_eq_self]

@[simp] theorem rowLE_rowProj : A.RowLE B.rowProj ↔ A.RowLE B := by
  rw [rowLE_iff_mul_rowProj, rowProj_rowProj, ← rowLE_iff_mul_rowProj]

@[simp] theorem rowProj_rowLE : A.rowProj.RowLE B ↔ A.RowLE B :=
  ⟨fun h => (show A.RowLE A.rowProj by simp).trans h, fun h => h.mul_left A.pinv⟩

theorem RowLE.proj_mul_proj (h : A.RowLE B) : A.rowProj * B.rowProj = A.rowProj :=
  (rowProj_rowLE.mpr h).mul_rowProj

theorem RowLE.proj_mul_proj' (h : A.RowLE B) : B.rowProj * A.rowProj = A.rowProj := by
  rw [← adj_eq_iff, adj_mul, adj_rowProj, adj_rowProj, h.proj_mul_proj]

theorem rowProj_eq_iff : A.rowProj = B.rowProj ↔ A.RowLE B ∧ B.RowLE A := by
  constructor
  · intro h
    exact ⟨rowLE_rowProj.mp (by rw [← h]; simp), rowLE_rowProj.mp (by rw [h]; simp)⟩
  · rintro ⟨h, h'⟩
    exact h.proj_mul_proj.symm.trans h'.proj_mul_proj'

theorem IsFullCol.rowLE (h : B.IsFullCol) (A : QMat ι κ) : A.RowLE B := by
  have := h.finite
  rw [rowLE_iff_mul_rowProj, rowProj_eq_one.mpr h, mul_one]

theorem rowLE_iff_kernel : A.RowLE B ↔ ∀ v : QCol κ, B * v = 0 → A * v = 0 := by
  refine ⟨fun h _ => h.mul_eq_zero, fun h => ?_⟩
  rw [rowLE_iff_mul_rowProj]
  refine ext_col fun i => ?_
  rw [mul_assoc, ← sub_eq_zero, ← mul_sub]
  exact h _ (by rw [mul_sub, ← mul_assoc, mul_rowProj, sub_self])

theorem rowLE_iff_ker_le : A.RowLE B ↔ LinearMap.ker B.colMap ≤ LinearMap.ker A.colMap :=
  rowLE_iff_kernel.trans (by rfl)

variable {v : QRow κ}

theorem mem_rowSpace : v ∈ A.rowSpace ↔ ∃ x : QRow ι, x * A = v := Iff.rfl

theorem rowLE_iff_mem : v.RowLE A ↔ v ∈ A.rowSpace := by
  rw [RowLE, mem_rowSpace]
  exact exists_congr fun _ => eq_comm

theorem rowLE_iff_rows : A.RowLE B ↔ ∀ i : ι, (unitRow i * A).RowLE B := by
  refine ⟨fun h i => h.mul_left _, fun h => ?_⟩
  rw [rowLE_iff_mul_rowProj]
  exact ext_row fun i => by rw [← mul_assoc, (h i).mul_rowProj]

theorem rowLE_iff_space_le : A.RowLE B ↔ A.rowSpace ≤ B.rowSpace :=
  ⟨fun h _ hv => rowLE_iff_mem.mp ((rowLE_iff_mem.mpr hv).trans h),
   fun h => rowLE_iff_rows.mpr fun _ => rowLE_iff_mem.mpr (h (mem_rowSpace.mpr ⟨_, rfl⟩))⟩

theorem RowLE.space_le (h : A.RowLE B) : A.rowSpace ≤ B.rowSpace :=
  rowLE_iff_space_le.mp h

theorem rowSpace_eq_iff : A.rowSpace = B.rowSpace ↔ A.RowLE B ∧ B.RowLE A := by
  rw [le_antisymm_iff, ← rowLE_iff_space_le, ← rowLE_iff_space_le]

theorem rowSpace_eq_iff_proj : A.rowSpace = B.rowSpace ↔ A.rowProj = B.rowProj := by
  rw [rowSpace_eq_iff, rowProj_eq_iff]

end

section

variable {A A' : QMat κ ι} {B : QMat κ η} {C : QMat κ δ}

theorem ColLE.colProj_mul (h : A.ColLE B) : B.colProj * A = A := by
  obtain ⟨X, rfl⟩ := h
  rw [← mul_assoc, QMat.colProj_mul]

theorem colLE_iff_colProj_mul : A.ColLE B ↔ B.colProj * A = A :=
  ⟨ColLE.colProj_mul, fun h => ⟨B.pinv * A, by rw [← mul_assoc]; exact h.symm⟩⟩

theorem ColLE.factor (h : A.ColLE B) : B * (B.pinv * A) = A := by
  rw [← mul_assoc]; exact h.colProj_mul

@[simp] theorem mul_colLE (B : QMat κ η) (X : QMat η ι) : (B * X).ColLE B := ⟨X, rfl⟩

@[simp, refl] theorem ColLE.refl (A : QMat κ ι) : A.ColLE A :=
  colLE_iff_colProj_mul.mpr (QMat.colProj_mul _)

theorem ColLE.trans (h : A.ColLE B) (h' : B.ColLE C) : A.ColLE C := by
  obtain ⟨X, rfl⟩ := h
  obtain ⟨Y, rfl⟩ := h'
  exact ⟨Y * X, by rw [← mul_assoc]⟩

theorem ColLE.mul_right (h : A.ColLE B) (X : QMat ι δ) : (A * X).ColLE B :=
  (mul_colLE A X).trans h

theorem ColLE.mul_left (h : A.ColLE B) (X : QMat δ κ) : (X * A).ColLE (X * B) := by
  obtain ⟨Y, rfl⟩ := h
  exact ⟨Y, by rw [← mul_assoc]⟩

theorem ColLE.adj (h : A.ColLE B) : A.adj.RowLE B.adj := by
  obtain ⟨X, rfl⟩ := h
  exact ⟨X.adj, by rw [adj_mul]⟩

theorem ColLE.add (h : A.ColLE B) (h' : A'.ColLE B) : (A + A').ColLE B := by
  rw [colLE_iff_colProj_mul, mul_add, h.colProj_mul, h'.colProj_mul]

theorem ColLE.sub (h : A.ColLE B) (h' : A'.ColLE B) : (A - A').ColLE B := by
  rw [colLE_iff_colProj_mul, mul_sub, h.colProj_mul, h'.colProj_mul]

theorem ColLE.neg (h : A.ColLE B) : (-A).ColLE B := by
  rw [colLE_iff_colProj_mul, mul_neg, h.colProj_mul]

theorem ColLE.smul (h : A.ColLE B) (x : ℝ) : (x • A).ColLE B := by
  rw [colLE_iff_colProj_mul, mul_smul, h.colProj_mul]

@[simp] theorem zero_colLE (B : QMat κ η) : (0 : QMat κ ι).ColLE B := by
  rw [colLE_iff_colProj_mul, mul_zero]

@[simp] theorem colLE_zero : A.ColLE (0 : QMat κ η) ↔ A = 0 := by
  rw [colLE_iff_colProj_mul, colProj_zero, zero_mul, eq_comm]

@[simp] theorem colLE_one [Finite κ] (A : QMat κ ι) : A.ColLE (1 : QMat κ κ) := by
  rw [colLE_iff_colProj_mul, colProj_one, one_mul]

theorem sum_colLE {α : Type*} {s : Finset α} {f : α → QMat κ ι}
    (h : ∀ i ∈ s, (f i).ColLE B) : (∑ i ∈ s, f i).ColLE B := by
  rw [colLE_iff_colProj_mul, mul_sum]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).colProj_mul)

theorem ColLE.mul_eq (h : A.ColLE B) {X Y : QMat δ κ} (he : X * B = Y * B) :
    X * A = Y * A := by
  obtain ⟨Z, rfl⟩ := h
  rw [← mul_assoc, ← mul_assoc, he]

theorem ColLE.mul_eq_zero (h : A.ColLE B) {X : QMat δ κ} (he : X * B = 0) :
    X * A = 0 := by
  obtain ⟨Z, rfl⟩ := h
  rw [← mul_assoc, he, zero_mul]

theorem ColLE.rows (h : A.ColLE B) {s} (hb : B.Rows s) : A.Rows s := by
  obtain ⟨Z, rfl⟩ := h
  exact hb.mul _

@[simp] theorem colLE_diagId {s} : A.ColLE (diagId s) ↔ A.Rows s := by
  rw [colLE_iff_colProj_mul, colProj_diagId, diagId_mul_eq_self]

@[simp] theorem colLE_colProj : A.ColLE B.colProj ↔ A.ColLE B := by
  rw [colLE_iff_colProj_mul, colProj_colProj, ← colLE_iff_colProj_mul]

@[simp] theorem colProj_colLE : A.colProj.ColLE B ↔ A.ColLE B :=
  ⟨fun h => (show A.ColLE A.colProj by simp).trans h, fun h => h.mul_right A.pinv⟩

theorem ColLE.proj_mul_proj (h : A.ColLE B) : B.colProj * A.colProj = A.colProj :=
  (colProj_colLE.mpr h).colProj_mul

theorem ColLE.proj_mul_proj' (h : A.ColLE B) : A.colProj * B.colProj = A.colProj := by
  rw [← adj_eq_iff, adj_mul, adj_colProj, adj_colProj, h.proj_mul_proj]

theorem colProj_eq_iff : A.colProj = B.colProj ↔ A.ColLE B ∧ B.ColLE A := by
  constructor
  · intro h
    exact ⟨colLE_colProj.mp (by rw [← h]; simp), colLE_colProj.mp (by rw [h]; simp)⟩
  · rintro ⟨h, h'⟩
    exact h.proj_mul_proj.symm.trans h'.proj_mul_proj'

theorem IsFullRow.colLE (h : B.IsFullRow) (A : QMat κ ι) : A.ColLE B := by
  have := h.finite
  rw [colLE_iff_colProj_mul, colProj_eq_one.mpr h, one_mul]

theorem colLE_iff_kernel : A.ColLE B ↔ ∀ v : QRow κ, v * B = 0 → v * A = 0 := by
  refine ⟨fun h _ => h.mul_eq_zero, fun h => ?_⟩
  rw [colLE_iff_colProj_mul]
  refine ext_row fun i => ?_
  rw [← mul_assoc, ← sub_eq_zero, ← sub_mul]
  exact h _ (by rw [sub_mul, mul_assoc, colProj_mul, sub_self])

theorem colLE_iff_ker_le : A.ColLE B ↔ LinearMap.ker B.rowMap ≤ LinearMap.ker A.rowMap :=
  colLE_iff_kernel.trans (by rfl)

variable {v : QCol κ}

theorem mem_colSpace : v ∈ A.colSpace ↔ ∃ x : QCol ι, A * x = v := Iff.rfl

theorem colLE_iff_mem : v.ColLE A ↔ v ∈ A.colSpace := by
  rw [ColLE, mem_colSpace]
  exact exists_congr fun _ => eq_comm

theorem colLE_iff_cols : A.ColLE B ↔ ∀ i : ι, (A * unitCol i).ColLE B := by
  refine ⟨fun h i => h.mul_right _, fun h => ?_⟩
  rw [colLE_iff_colProj_mul]
  exact ext_col fun i => by rw [mul_assoc, (h i).colProj_mul]

theorem colLE_iff_space_le : A.ColLE B ↔ A.colSpace ≤ B.colSpace :=
  ⟨fun h _ hv => colLE_iff_mem.mp ((colLE_iff_mem.mpr hv).trans h),
   fun h => colLE_iff_cols.mpr fun _ => colLE_iff_mem.mpr (h (mem_colSpace.mpr ⟨_, rfl⟩))⟩

theorem ColLE.space_le (h : A.ColLE B) : A.colSpace ≤ B.colSpace :=
  colLE_iff_space_le.mp h

theorem colSpace_eq_iff : A.colSpace = B.colSpace ↔ A.ColLE B ∧ B.ColLE A := by
  rw [le_antisymm_iff, ← colLE_iff_space_le, ← colLE_iff_space_le]

theorem colSpace_eq_iff_proj : A.colSpace = B.colSpace ↔ A.colProj = B.colProj := by
  rw [colSpace_eq_iff, colProj_eq_iff]

end

section

variable {A : QMat ι κ} {B : QMat η κ}

@[simp] theorem colLE_adj_adj : A.adj.ColLE B.adj ↔ A.RowLE B :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, RowLE.adj⟩

@[simp] theorem rowSpace_rowProj (A : QMat ι κ) : A.rowProj.rowSpace = A.rowSpace := by
  rw [rowSpace_eq_iff_proj, rowProj_rowProj]

theorem rowSpace_pinv (A : QMat ι κ) : A.pinv.rowSpace = A.adj.rowSpace := by
  rw [rowSpace_eq_iff_proj, rowProj_pinv, rowProj_adj]

@[simp] theorem rowSpace_zero : (0 : QMat ι κ).rowSpace = ⊥ := by
  ext
  rw [← rowLE_iff_mem, rowLE_zero, Submodule.mem_bot]

@[simp] theorem rowSpace_eq_bot : A.rowSpace = ⊥ ↔ A = 0 := by
  rw [← rowSpace_zero (ι := ι), rowSpace_eq_iff]
  simp

@[simp] theorem rowProj_eq_zero : A.rowProj = 0 ↔ A = 0 := by
  rw [← rowSpace_eq_bot, rowSpace_rowProj, rowSpace_eq_bot]

theorem IsFullCol.rowSpace_eq_top (h : A.IsFullCol) : A.rowSpace = ⊤ :=
  top_unique fun _ _ => rowLE_iff_mem.mp (h.rowLE _)

@[simp] theorem rowSpace_one [Finite κ] : (1 : QMat κ κ).rowSpace = ⊤ :=
  isFullCol_one.rowSpace_eq_top

theorem RowLE.isFullCol (h : A.RowLE B) (hA : A.IsFullCol) : B.IsFullCol :=
  fun _ hx => hA _ (h.mul_eq_zero hx)

@[simp] theorem rowSpace_eq_top : A.rowSpace = ⊤ ↔ A.IsFullCol := by
  refine ⟨fun h x hx => ?_, IsFullCol.rowSpace_eq_top⟩
  refine ext_row fun i => ?_
  have hi : (unitRow i).RowLE A := by rw [rowLE_iff_mem, h]; exact trivial
  rw [hi.mul_eq_zero hx, mul_zero]

theorem rowSpace_mul (A : QMat ι κ) (X : QMat κ δ) :
    (A * X).rowSpace = A.rowSpace.map X.rowMap := by
  ext v
  rw [mem_rowSpace, Submodule.mem_map]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x * A, mem_rowSpace.mpr ⟨_, rfl⟩, by rw [rowMap_apply, mul_assoc]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := mem_rowSpace.mp hw
    exact ⟨x, by rw [rowMap_apply, mul_assoc]⟩

theorem rowSpace_add_le (A B : QMat ι κ) :
    (A + B).rowSpace ≤ A.rowSpace ⊔ B.rowSpace := by
  intro v hv
  obtain ⟨x, rfl⟩ := mem_rowSpace.mp hv
  rw [mul_add]
  exact Submodule.add_mem_sup (mem_rowSpace.mpr ⟨_, rfl⟩) (mem_rowSpace.mpr ⟨_, rfl⟩)

@[simp] theorem rowProj_gram (A : QMat ι κ) : (A.adj * A).rowProj = A.rowProj := by
  rw [rowProj_eq_iff]
  refine ⟨mul_rowLE .., A.pinv.adj, ?_⟩
  rw [← mul_assoc, ← adj_mul, mul_pinv_self, adj_colProj, colProj_mul]

@[simp] theorem rowSpace_gram (A : QMat ι κ) : (A.adj * A).rowSpace = A.rowSpace :=
  rowSpace_eq_iff_proj.mpr (rowProj_gram A)

@[simp] theorem rowLE_gram : A.RowLE (B.adj * B) ↔ A.RowLE B := by
  rw [rowLE_iff_space_le, rowSpace_gram, ← rowLE_iff_space_le]

theorem rowSpace_mul_of_isFullCol {X : QMat δ ι} (h : X.IsFullCol) (A : QMat ι κ) :
    (X * A).rowSpace = A.rowSpace := by
  rw [rowSpace_mul, h.rowSpace_eq_top, Submodule.map_top]
  rfl

@[simp] theorem cols_rowProj {s} : A.rowProj.Cols s ↔ A.Cols s := by
  rw [← rowLE_diagId, rowProj_rowLE, rowLE_diagId]

@[simp] theorem rows_rowProj {s} : A.rowProj.Rows s ↔ A.Cols s := by
  rw [← cols_adj, adj_rowProj, cols_rowProj]

@[simp] theorem on_rowProj {s} : A.rowProj.On s ↔ A.Cols s := by simp [On]

@[simp] theorem cols_pinv {s} : A.pinv.Cols s ↔ A.Rows s := by
  rw [← rowLE_diagId, rowLE_iff_space_le, rowSpace_pinv,
    ← rowLE_iff_space_le, rowLE_diagId, cols_adj]

end

section

variable {A : QMat κ ι} {B : QMat κ η}

@[simp] theorem rowLE_adj_adj : A.adj.RowLE B.adj ↔ A.ColLE B :=
  ⟨fun h => by simpa only [adj_adj] using h.adj, ColLE.adj⟩

@[simp] theorem colSpace_colProj (A : QMat κ ι) : A.colProj.colSpace = A.colSpace := by
  rw [colSpace_eq_iff_proj, colProj_colProj]

theorem colSpace_pinv (A : QMat κ ι) : A.pinv.colSpace = A.adj.colSpace := by
  rw [colSpace_eq_iff_proj, colProj_pinv, colProj_adj]

@[simp] theorem colSpace_zero : (0 : QMat κ ι).colSpace = ⊥ := by
  ext
  rw [← colLE_iff_mem, colLE_zero, Submodule.mem_bot]

@[simp] theorem colSpace_eq_bot : A.colSpace = ⊥ ↔ A = 0 := by
  rw [← colSpace_zero (ι := ι), colSpace_eq_iff]
  simp

@[simp] theorem colProj_eq_zero : A.colProj = 0 ↔ A = 0 := by
  rw [← colSpace_eq_bot, colSpace_colProj, colSpace_eq_bot]

theorem IsFullRow.colSpace_eq_top (h : A.IsFullRow) : A.colSpace = ⊤ :=
  top_unique fun _ _ => colLE_iff_mem.mp (h.colLE _)

@[simp] theorem colSpace_one [Finite κ] : (1 : QMat κ κ).colSpace = ⊤ :=
  isFullRow_one.colSpace_eq_top

theorem ColLE.isFullRow (h : A.ColLE B) (hA : A.IsFullRow) : B.IsFullRow :=
  fun _ hx => hA _ (h.mul_eq_zero hx)

@[simp] theorem colSpace_eq_top : A.colSpace = ⊤ ↔ A.IsFullRow := by
  refine ⟨fun h x hx => ?_, IsFullRow.colSpace_eq_top⟩
  refine ext_col fun i => ?_
  have hi : (unitCol i).ColLE A := by rw [colLE_iff_mem, h]; exact trivial
  rw [hi.mul_eq_zero hx, zero_mul]

theorem colSpace_mul (X : QMat δ κ) (A : QMat κ ι) :
    (X * A).colSpace = A.colSpace.map X.colMap := by
  ext v
  rw [mem_colSpace, Submodule.mem_map]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨A * x, mem_colSpace.mpr ⟨_, rfl⟩, by rw [colMap_apply, ← mul_assoc]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := mem_colSpace.mp hw
    exact ⟨x, by rw [colMap_apply, ← mul_assoc]⟩

theorem colSpace_add_le (A B : QMat κ ι) :
    (A + B).colSpace ≤ A.colSpace ⊔ B.colSpace := by
  intro v hv
  obtain ⟨x, rfl⟩ := mem_colSpace.mp hv
  rw [add_mul]
  exact Submodule.add_mem_sup (mem_colSpace.mpr ⟨_, rfl⟩) (mem_colSpace.mpr ⟨_, rfl⟩)

@[simp] theorem colProj_gram (A : QMat κ ι) : (A * A.adj).colProj = A.colProj := by
  rw [colProj_eq_iff]
  refine ⟨mul_colLE .., A.pinv.adj, ?_⟩
  rw [mul_assoc, ← adj_mul, pinv_mul_self, adj_rowProj, mul_rowProj]

@[simp] theorem colSpace_gram (A : QMat κ ι) : (A * A.adj).colSpace = A.colSpace :=
  colSpace_eq_iff_proj.mpr (colProj_gram A)

@[simp] theorem colLE_gram : A.ColLE (B * B.adj) ↔ A.ColLE B := by
  rw [colLE_iff_space_le, colSpace_gram, ← colLE_iff_space_le]

theorem colSpace_mul_of_isFullRow {X : QMat ι δ} (h : X.IsFullRow) (A : QMat κ ι) :
    (A * X).colSpace = A.colSpace := by
  rw [colSpace_mul, h.colSpace_eq_top, Submodule.map_top]
  rfl

@[simp] theorem rows_colProj {s} : A.colProj.Rows s ↔ A.Rows s := by
  rw [← colLE_diagId, colProj_colLE, colLE_diagId]

@[simp] theorem cols_colProj {s} : A.colProj.Cols s ↔ A.Rows s := by
  rw [← rows_adj, adj_colProj, rows_colProj]

@[simp] theorem on_colProj {s} : A.colProj.On s ↔ A.Rows s := by simp [On]

@[simp] theorem rows_pinv {s} : A.pinv.Rows s ↔ A.Cols s := by
  rw [← colLE_diagId, colLE_iff_space_le, colSpace_pinv,
    ← colLE_iff_space_le, colLE_diagId, rows_adj]

end


section

variable {A : QMat ι κ}

@[simp] theorem on_pinv {X : QMat ι ι} {s} : X.pinv.On s ↔ X.On s := by simp [On, and_comm]

@[simp] theorem pinv_eq_zero : A.pinv = 0 ↔ A = 0 := by
  exact ⟨fun h => by rw [← pinv_pinv A, h, pinv_zero], fun h => by rw [h, pinv_zero]⟩

theorem Rows.rowSpace_pick {s} (h : A.Rows s) : (pick s * A).rowSpace = A.rowSpace := by
  rw [rowSpace_eq_iff]
  refine ⟨mul_rowLE .., (pick s).adj, ?_⟩
  rw [← mul_assoc, adj_mul_pick, h.diagId_mul]

theorem Cols.colSpace_pick {s} (h : A.Cols s) : (A * (pick s).adj).colSpace = A.colSpace := by
  rw [colSpace_eq_iff]
  refine ⟨mul_colLE .., pick s, ?_⟩
  rw [mul_assoc, adj_mul_pick, h.mul_diagId]

instance (A : QMat ι κ) : FiniteDimensional ℝ A.rowSpace := by
  obtain ⟨s, h⟩ := A.exists_rows
  rw [← h.rowSpace_pick, rowSpace]
  infer_instance

instance (A : QMat ι κ) : FiniteDimensional ℝ A.colSpace := by
  obtain ⟨s, h⟩ := A.exists_cols
  rw [← h.colSpace_pick, colSpace]
  infer_instance

@[simp] theorem pinv_smul (x : ℝ) (A : QMat ι κ) : (x • A).pinv = x⁻¹ • A.pinv := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have h : (x • A) * (x⁻¹ • A.pinv) = A.colProj := by
    rw [smul_mul, mul_smul, smul_inv_smul₀ hx]; rfl
  have h' : (x⁻¹ • A.pinv) * (x • A) = A.rowProj := by
    rw [smul_mul, mul_smul, inv_smul_smul₀ hx]; rfl
  apply IsPinv.pinv_eq
  exact ⟨by rw [h, mul_smul, colProj_mul], by rw [h', mul_smul, rowProj_mul_pinv],
    by rw [h, adj_colProj], by rw [h', adj_rowProj]⟩

@[simp] theorem pinv_neg (A : QMat ι κ) : (-A).pinv = -A.pinv := by
  rw [← neg_one_smul ℝ A, pinv_smul, inv_neg_one, neg_one_smul]

theorem rowProj_smul {x : ℝ} (hx : x ≠ 0) (A : QMat ι κ) :
    (x • A).rowProj = A.rowProj := by
  rw [rowProj, pinv_smul, smul_mul, mul_smul, inv_smul_smul₀ hx]; rfl

theorem colProj_smul {x : ℝ} (hx : x ≠ 0) (A : QMat ι κ) :
    (x • A).colProj = A.colProj := by
  rw [colProj, pinv_smul, smul_mul, mul_smul, smul_inv_smul₀ hx]; rfl

theorem rowSpace_smul {x : ℝ} (hx : x ≠ 0) (A : QMat ι κ) :
    (x • A).rowSpace = A.rowSpace :=
  rowSpace_eq_iff_proj.mpr (rowProj_smul hx _)

@[simp] theorem rowProj_neg (A : QMat ι κ) : (-A).rowProj = A.rowProj := by
  rw [← neg_one_smul ℝ, rowProj_smul (neg_ne_zero.mpr one_ne_zero)]

@[simp] theorem rowSpace_neg (A : QMat ι κ) : (-A).rowSpace = A.rowSpace :=
  rowSpace_eq_iff_proj.mpr (rowProj_neg _)

theorem colSpace_smul {x : ℝ} (hx : x ≠ 0) (A : QMat ι κ) :
    (x • A).colSpace = A.colSpace :=
  colSpace_eq_iff_proj.mpr (colProj_smul hx _)

@[simp] theorem colProj_neg (A : QMat ι κ) : (-A).colProj = A.colProj := by
  rw [← neg_one_smul ℝ, colProj_smul (neg_ne_zero.mpr one_ne_zero)]

@[simp] theorem colSpace_neg (A : QMat ι κ) : (-A).colSpace = A.colSpace :=
  colSpace_eq_iff_proj.mpr (colProj_neg _)

end

end OAI.NumberTheory.BSD.RADCOM.QMat
