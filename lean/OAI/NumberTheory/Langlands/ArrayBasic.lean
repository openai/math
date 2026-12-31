module

public import OAI.NumberTheory.Langlands.PP.ArrayMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mat.MatKron
public import OAI.NumberTheory.Langlands.CutsBlock

/-! Elementary cylinder and rectangle identities. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections.Packet Mat
open scoped Ac

variable {a b c : Mat}

namespace RawPP

variable {S : RawPP Mat}

theorem cols_block (S : RawPP Mat) (b) (p : S.pred a) :
    S.cols b p = S.block (byCol a b) (fun _ => p) := rfl

theorem Model.mem_cols (M : S.Model) (p : S.pred a) (x : M.El (Mat.prod a b)) :
    M.mem (S.cols b p) x ↔ ∀ j, M.mem p (M.act (col j) x) :=
  M.mem_block (byCol a b) (fun _ => p) x

theorem rows_block (S : RawPP Mat) (b) (p : S.pred a) :
    S.rows b p = S.block (byRow b a) (fun _ => p) := rfl

theorem Model.mem_rows (M : S.Model) (p : S.pred a) (x : M.El (Mat.prod b a)) :
    M.mem (S.rows b p) x ↔ ∀ j, M.mem p (M.act (row j) x) :=
  M.mem_block (byRow b a) (fun _ => p) x

theorem Model.mem_rect (M : S.Model) (p : S.pred a) (q : S.pred b) (x : M.El (Mat.prod a b)) :
    M.mem (S.rect p q) x ↔
    (∀ j, M.mem p (M.act (col j) x)) ∧ (∀ i, M.mem q (M.act (row i) x)) := by
  rw [rect, M.mem_inf, M.mem_cols, M.mem_rows]

end RawPP

namespace PP
variable (S : PP Mat)

@[simp] theorem cols_bot : S.cols b (⊥ : S.pred a) = ⊥ :=
  S.block_bot (byCol a b)

@[simp] theorem cols_top : S.cols b (⊤ : S.pred a) = ⊤ :=
  S.block_top (byCol a b)

theorem le_cols {r : S.pred (Mat.prod a b)} {p : S.pred a} :
    r ≤ S.cols b p ↔ ∀ j, S.map (col j) r ≤ p :=
  S.le_block (byCol a b) (fun _ => p)

theorem cols_le {r : S.pred (Mat.prod a b)} {p : S.pred a} :
    S.cols b p ≤ r ↔ ∀ j, S.map (tr (col j)) p ≤ r :=
  S.block_le (byCol a b) (fun _ => p)

theorem cols_sup (b) (p p' : S.pred a) :
    S.cols b (p ⊔ p') = S.cols b p ⊔ S.cols b p' :=
  S.block_sup (byCol a b) (fun _ => p) (fun _ => p')

theorem cols_inf (b) (p p' : S.pred a) :
    S.cols b (p ⊓ p') = S.cols b p ⊓ S.cols b p' :=
  S.block_inf (byCol a b) (fun _ => p) (fun _ => p')

@[simp] theorem map_col_cols (j : Idx b) (p : S.pred a) :
    S.map (col j) (S.cols b p) = p :=
  S.map_proj_block (byCol a b) (fun _ => p) j

@[simp] theorem pre_tr_col_cols (j : Idx b) (p : S.pred a) :
    S.pre (tr (col j)) (S.cols b p) = p :=
  S.pre_incl_block (byCol a b) (fun _ => p) j

theorem map_cols (b) (f : Mor a c) (p : S.pred a) :
    S.map (kron f (aid b)) (S.cols b p) = S.cols b (S.map f p) :=
  S.map_block (byCol a b) (fun _ => p) (byCol c b) (kron f (aid b)) (fun _ => f) (kron_aid_col f)

theorem pre_cols (b) (f : Mor a c) (p : S.pred c) :
    S.pre (kron f (aid b)) (S.cols b p) = S.cols b (S.pre f p) :=
  S.pre_block (byCol a b) (byCol c b) (fun _ => p) (kron f (aid b)) (fun _ => f) (kron_aid_col f)

@[simp] theorem rows_bot : S.rows b (⊥ : S.pred a) = ⊥ :=
  S.block_bot (byRow b a)

@[simp] theorem rows_top : S.rows b (⊤ : S.pred a) = ⊤ :=
  S.block_top (byRow b a)

theorem le_rows {r : S.pred (Mat.prod b a)} {p : S.pred a} :
    r ≤ S.rows b p ↔ ∀ j, S.map (row j) r ≤ p :=
  S.le_block (byRow b a) (fun _ => p)

theorem rows_le {r : S.pred (Mat.prod b a)} {p : S.pred a} :
    S.rows b p ≤ r ↔ ∀ j, S.map (tr (row j)) p ≤ r :=
  S.block_le (byRow b a) (fun _ => p)

theorem rows_sup (b) (p p' : S.pred a) :
    S.rows b (p ⊔ p') = S.rows b p ⊔ S.rows b p' :=
  S.block_sup (byRow b a) (fun _ => p) (fun _ => p')

theorem rows_inf (b) (p p' : S.pred a) :
    S.rows b (p ⊓ p') = S.rows b p ⊓ S.rows b p' :=
  S.block_inf (byRow b a) (fun _ => p) (fun _ => p')

@[simp] theorem map_row_rows (j : Idx b) (p : S.pred a) :
    S.map (row j) (S.rows b p) = p :=
  S.map_proj_block (byRow b a) (fun _ => p) j

@[simp] theorem pre_tr_row_rows (j : Idx b) (p : S.pred a) :
    S.pre (tr (row j)) (S.rows b p) = p :=
  S.pre_incl_block (byRow b a) (fun _ => p) j

theorem map_rows (b) (f : Mor a c) (p : S.pred a) :
    S.map (kron (aid b) f) (S.rows b p) = S.rows b (S.map f p) :=
  S.map_block (byRow b a) (fun _ => p) (byRow b c) (kron (aid b) f) (fun _ => f) (aid_kron_row f)

theorem pre_rows (b) (f : Mor a c) (p : S.pred c) :
    S.pre (kron (aid b) f) (S.rows b p) = S.rows b (S.pre f p) :=
  S.pre_block (byRow b a) (byRow b c) (fun _ => p) (kron (aid b) f) (fun _ => f) (aid_kron_row f)

variable (p p' : S.pred a) (q q' : S.pred b)

@[simp] theorem rect_bot : S.rect p (⊥ : S.pred b) = ⊥ := by
  simp [RawPP.rect]

@[simp] theorem bot_rect : S.rect (⊥ : S.pred a) q = ⊥ := by
  simp [RawPP.rect]

@[simp] theorem rect_top : S.rect p (⊤ : S.pred b) = S.cols b p := by
  simp [RawPP.rect]

@[simp] theorem top_rect : S.rect (⊤ : S.pred a) q = S.rows a q := by
  simp [RawPP.rect]

theorem rect_inf_inf :
    S.rect (p ⊓ p') (q ⊓ q') = S.rect p q ⊓ S.rect p' q' := by
  simp only [RawPP.rect, cols_inf, rows_inf]
  ac_rfl

theorem rect_inf :
    S.rect p (q ⊓ q') = S.rect p q ⊓ S.rect p q' := by
  rw [← rect_inf_inf]; simp

theorem inf_rect :
    S.rect (p ⊓ p') q = S.rect p q ⊓ S.rect p' q := by
  rw [← rect_inf_inf]; simp

@[simp] theorem corect_bot : S.corect p (⊥ : S.pred b) = S.cols b p := by
  simp [RawPP.corect]

@[simp] theorem bot_corect : S.corect (⊥ : S.pred a) q = S.rows a q := by
  simp [RawPP.corect]

@[simp] theorem corect_top : S.corect p (⊤ : S.pred b) = ⊤ := by
  simp [RawPP.corect]

@[simp] theorem top_corect : S.corect (⊤ : S.pred a) q = ⊤ := by
  simp [RawPP.corect]

theorem corect_sup_sup :
    S.corect (p ⊔ p') (q ⊔ q') = S.corect p q ⊔ S.corect p' q' := by
  simp only [RawPP.corect, cols_sup, rows_sup]
  ac_rfl

theorem corect_sup :
    S.corect p (q ⊔ q') = S.corect p q ⊔ S.corect p q' := by
  rw [← corect_sup_sup]; simp

theorem sup_corect :
    S.corect (p ⊔ p') q = S.corect p q ⊔ S.corect p' q := by
  rw [← corect_sup_sup]; simp

end PP

namespace RawPP.Length

variable {G : Type} [AddCommGroup G]

theorem block_sum {C : Ac} {S : PP C} (l : S.Length G) {ι : Type*} [Fintype ι]
    {X : ι → C} (P : BiproData X) (p : ∀ i, S.pred (X i)) :
    l (S.block P p) = ∑ i, l (p i) :=
  S.block_additive P p l.val l.bot (fun f _ _ r _ => l.add f r)

variable {S : PP Mat} (l : S.Length G)

theorem cols (b) (p : S.pred a) :
    l (S.cols b p) = Fintype.card (Idx b) • l p :=
  (l.block_sum (byCol a b) (fun _ => p)).trans (by simp)

theorem rows (a) (p : S.pred b) :
    l (S.rows a p) = Fintype.card (Idx a) • l p :=
  (l.block_sum (byRow a b) (fun _ => p)).trans (by simp)

theorem top_mat (a) :
    l (⊤ : S.pred a) = Fintype.card (Idx a) • l (⊤ : S.pred Mat.one) := by
  simpa using!  l.block_sum (byCoord a) (fun _ => ⊤)

end RawPP.Length

theorem ArithmeticIntersections.Packet.UnitPP.len_top {R : Type} [CommRing R] [LinearOrder R] (S : UnitPP R) (a) :
    S.len (⊤ : S.pred a) = Fintype.card (Idx a) := by
  rw [S.len.top_mat, S.len_one, nsmul_one]

end OAI.NumberTheory.Langlands
