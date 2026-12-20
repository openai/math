module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Block
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Algebra of block projections
Lemmas used by the `hblock` tactic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ γ δ : Type}

namespace QMat

theorem eq_iff_top_bot (A B : QMat (ι ⊕ κ) γ) :
    A = B ↔ A.top = B.top ∧ A.bot = B.bot :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => by
    rw [← vcat_top_bot A, h.1, h.2, vcat_top_bot]⟩

theorem eq_iff_left_right (A B : QMat γ (ι ⊕ κ)) :
    A = B ↔ A.left = B.left ∧ A.right = B.right :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => by
    rw [← hcat_left_right A, h.1, h.2, hcat_left_right]⟩

theorem Rows.top {A : QMat (ι ⊕ κ) γ} {s} (h : A.Rows s) :
    A.top.Rows s.toLeft :=
  fun _ _ p => Finset.mem_toLeft.mpr (h p)

theorem Rows.bot {A : QMat (ι ⊕ κ) γ} {s} (h : A.Rows s) :
    A.bot.Rows s.toRight :=
  fun _ _ p => Finset.mem_toRight.mpr (h p)

theorem Rows.left {A : QMat γ (ι ⊕ κ)} {s} (h : A.Rows s) :
    A.left.Rows s := fun _ _ p => h p

theorem Rows.right {A : QMat γ (ι ⊕ κ)} {s} (h : A.Rows s) :
    A.right.Rows s := fun _ _ p => h p

theorem mul_split (A : QMat γ (ι ⊕ κ)) (B : QMat (ι ⊕ κ) δ) :
    A * B = A.left * B.top + A.right * B.bot := by
  obtain ⟨s, h⟩ := B.exists_rows
  have h' : B.Rows (s.toLeft.disjSum s.toRight) := by
    rw [Finset.toLeft_disjSum_toRight]
    exact h
  apply ext; intro i j
  rw [add_apply, mul_apply_of_rows A h', Finset.sum_disjSum,
    mul_apply_of_rows _ h.top, mul_apply_of_rows _ h.bot]
  rfl

theorem tr_split (A : QMat (ι ⊕ κ) (ι ⊕ κ)) :
    A.tr = A.top.left.tr + A.bot.right.tr := by
  obtain ⟨s, h⟩ := A.exists_rows
  have h' : A.Rows (s.toLeft.disjSum s.toRight) := by
    rw [Finset.toLeft_disjSum_toRight]
    exact h
  rw [tr_of_rows h', Finset.sum_disjSum, tr_of_rows h.top.left, tr_of_rows h.bot.right]
  rfl

def topLinear : QMat (ι ⊕ κ) γ →ₗ[ℝ] QMat ι γ where
  toFun := top
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem top_zero : (0 : QMat (ι ⊕ κ) γ).top = 0 := rfl

theorem top_add (A B : QMat (ι ⊕ κ) γ) : (A+B).top = A.top + B.top := rfl

theorem top_sub (A B : QMat (ι ⊕ κ) γ) : (A-B).top = A.top - B.top := rfl

theorem top_neg (A : QMat (ι ⊕ κ) γ) : (-A).top = -A.top := rfl

theorem top_smul (r : ℝ) (A : QMat (ι ⊕ κ) γ) :
    (r • A).top = r • A.top := rfl

theorem top_mul (A : QMat (ι ⊕ κ) γ) (B : QMat γ δ) :
    (A * B).top = A.top * B := rfl

theorem top_hcat (A : QMat (ι ⊕ κ) γ) (B : QMat (ι ⊕ κ) δ) :
    (hcat A B).top = hcat A.top B.top :=
  ext (by rintro i (j|j) <;> rfl)

def botLinear : QMat (ι ⊕ κ) γ →ₗ[ℝ] QMat κ γ where
  toFun := bot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bot_zero : (0 : QMat (ι ⊕ κ) γ).bot = 0 := rfl

theorem bot_add (A B : QMat (ι ⊕ κ) γ) : (A+B).bot = A.bot + B.bot := rfl

theorem bot_sub (A B : QMat (ι ⊕ κ) γ) : (A-B).bot = A.bot - B.bot := rfl

theorem bot_neg (A : QMat (ι ⊕ κ) γ) : (-A).bot = -A.bot := rfl

theorem bot_smul (r : ℝ) (A : QMat (ι ⊕ κ) γ) :
    (r • A).bot = r • A.bot := rfl

theorem bot_mul (A : QMat (ι ⊕ κ) γ) (B : QMat γ δ) :
    (A * B).bot = A.bot * B := rfl

theorem bot_hcat (A : QMat (ι ⊕ κ) γ) (B : QMat (ι ⊕ κ) δ) :
    (hcat A B).bot = hcat A.bot B.bot :=
  ext (by rintro i (j|j) <;> rfl)

def leftLinear : QMat γ (ι ⊕ κ) →ₗ[ℝ] QMat γ ι where
  toFun := left
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem left_zero : (0 : QMat γ (ι ⊕ κ)).left = 0 := rfl

theorem left_add (A B : QMat γ (ι ⊕ κ)) : (A+B).left = A.left + B.left := rfl

theorem left_sub (A B : QMat γ (ι ⊕ κ)) : (A-B).left = A.left - B.left := rfl

theorem left_neg (A : QMat γ (ι ⊕ κ)) : (-A).left = -A.left := rfl

theorem left_smul (r : ℝ) (A : QMat γ (ι ⊕ κ)) :
    (r • A).left = r • A.left := rfl

theorem left_mul (A : QMat δ γ) (B : QMat γ (ι ⊕ κ)) :
    (A * B).left = A * B.left := rfl

theorem left_vcat (A : QMat γ (ι ⊕ κ)) (B : QMat δ (ι ⊕ κ)) :
    (vcat A B).left = vcat A.left B.left :=
  ext (by rintro (i|i) j <;> rfl)

def rightLinear : QMat γ (ι ⊕ κ) →ₗ[ℝ] QMat γ κ where
  toFun := right
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem right_zero : (0 : QMat γ (ι ⊕ κ)).right = 0 := rfl

theorem right_add (A B : QMat γ (ι ⊕ κ)) : (A+B).right = A.right + B.right := rfl

theorem right_sub (A B : QMat γ (ι ⊕ κ)) : (A-B).right = A.right - B.right := rfl

theorem right_neg (A : QMat γ (ι ⊕ κ)) : (-A).right = -A.right := rfl

theorem right_smul (r : ℝ) (A : QMat γ (ι ⊕ κ)) :
    (r • A).right = r • A.right := rfl

theorem right_mul (A : QMat δ γ) (B : QMat γ (ι ⊕ κ)) :
    (A * B).right = A * B.right := rfl

theorem right_vcat (A : QMat γ (ι ⊕ κ)) (B : QMat δ (ι ⊕ κ)) :
    (vcat A B).right = vcat A.right B.right :=
  ext (by rintro (i|i) j <;> rfl)

theorem top_left (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.left.top = A.top.left := rfl

theorem top_right (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.right.top = A.top.right := rfl

theorem bot_left (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.left.bot = A.bot.left := rfl

theorem bot_right (A : QMat (ι ⊕ κ) (γ ⊕ δ)) :
    A.right.bot = A.bot.right := rfl

section Diagonal

variable [Finite ι] [Finite κ]

theorem top_one : (1 : QMat (ι ⊕ κ) (ι ⊕ κ)).top = hcat 1 0 := by
  classical
  apply ext; rintro i (j|j) <;> simp [one_apply]

theorem top_diag (d : ι ⊕ κ → ℍ) :
    (diag d).top = hcat (diag fun i => d (.inl i)) 0 := by
  classical
  apply ext; rintro i (j|j) <;> simp [diag_apply]

theorem top_select (f : ι ⊕ κ → γ) :
    (select f).top = select (fun i => f (.inl i)) := rfl

theorem bot_one : (1 : QMat (ι ⊕ κ) (ι ⊕ κ)).bot = hcat 0 1 := by
  classical
  apply ext; rintro i (j|j) <;> simp [one_apply]

theorem bot_diag (d : ι ⊕ κ → ℍ) :
    (diag d).bot = hcat 0 (diag fun i => d (.inr i)) := by
  classical
  apply ext; rintro i (j|j) <;> simp [diag_apply]

theorem bot_select (f : ι ⊕ κ → γ) :
    (select f).bot = select (fun i => f (.inr i)) := rfl

end Diagonal

theorem select_inl_comp [Finite γ] (f : γ → ι) :
    select (fun i => (Sum.inl (f i) : ι ⊕ κ)) = hcat (select f) 0 := by
  classical
  apply ext; rintro i (j|j) <;> simp [select_apply]

theorem select_inl [Finite ι] :
    select (Sum.inl : ι → ι ⊕ κ) = hcat 1 0 :=
  select_inl_comp id

theorem select_inr_comp [Finite γ] (f : γ → κ) :
    select (fun i => (Sum.inr (f i) : ι ⊕ κ)) = hcat 0 (select f) := by
  classical
  apply ext; rintro i (j|j) <;> simp [select_apply]

theorem select_inr [Finite κ] :
    select (Sum.inr : κ → ι ⊕ κ) = hcat 0 1 :=
  select_inr_comp id

theorem select_eta_id [Finite ι] : select (fun i : ι => i) = 1 := rfl

theorem unitRow_inl (i : ι) :
    unitRow (.inl i : ι ⊕ κ) = hcat (unitRow i) 0 := by
  classical
  apply ext; rintro x (j|j) <;> simp [unitRow_apply]

theorem unitCol_inl (i : ι) :
    unitCol (.inl i : ι ⊕ κ) = vcat (unitCol i) 0 := by
  rw [← adj_unitRow, unitRow_inl, adj_hcat, adj_unitRow, adj_zero]

theorem unitRow_inr (i : κ) :
    unitRow (.inr i : ι ⊕ κ) = hcat 0 (unitRow i) := by
  classical
  apply ext; rintro x (j|j) <;> simp [unitRow_apply]

theorem unitCol_inr (i : κ) :
    unitCol (.inr i : ι ⊕ κ) = vcat 0 (unitCol i) := by
  rw [← adj_unitRow, unitRow_inr, adj_hcat, adj_unitRow, adj_zero]

theorem unitRow_unit (i : Unit) : unitRow i = 1 := by
  apply ext; simp [unitRow_apply, one_apply]

theorem unitCol_unit (i : Unit) : unitCol i = 1 := by
  rw [← adj_unitRow, unitRow_unit, adj_one]

theorem diag_unit (d : Unit → ℍ) : diag d = scalar (d ()) := by
  apply ext; simp [diag_apply]

end QMat

namespace HMat

/-- Hermitian reconstruction, used by `hblock`. -/
theorem top_mat (A : HMat (ι ⊕ κ)) :
    A.mat.top = QMat.hcat A.ul.mat A.ur :=
  (QMat.hcat_left_right _).symm

theorem bot_mat (A : HMat (ι ⊕ κ)) :
    A.mat.bot = QMat.hcat A.ur.adj A.lr.mat := by
  rw [adj_ur, mat_lr, QMat.hcat_left_right]

theorem eq_iff_mat (A B : HMat ι) : A = B ↔ A.mat = B.mat :=
  mat_inj.symm

end HMat
end OAI.NumberTheory.BSD.RADCOM

/-- Projection rewrite rules shared by the two passes of `hblock`. -/
register_simp_attr hblock_proj

/-- Rewrite rules for the first (expansion) pass of `hblock`. -/
register_simp_attr hblock_expand
