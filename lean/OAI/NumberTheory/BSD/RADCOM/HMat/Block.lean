module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs

/-!
# Block matrices
Concatenation and projection; Hermitian blocks.
No finiteness hypothesis on the axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ γ δ : Type}

namespace QMat

/-- Vertical concatenation. -/
def vcat (A : QMat ι γ) (B : QMat κ γ) : QMat (ι ⊕ κ) γ :=
  of (Sum.elim A B) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s.disjSum s', t ∪ t', ?_⟩
    rintro (i|i) j p
    · rw [Sum.elim_inl] at p
      exact ⟨Finset.inl_mem_disjSum.mpr (h p).1, Finset.mem_union_left _ (h p).2⟩
    · rw [Sum.elim_inr] at p
      exact ⟨Finset.inr_mem_disjSum.mpr (h' p).1, Finset.mem_union_right _ (h' p).2⟩)

@[simp] theorem vcat_inl (A : QMat ι γ) (B : QMat κ γ) (i j) :
    vcat A B (.inl i) j = A i j := rfl

@[simp] theorem vcat_inr (A : QMat ι γ) (B : QMat κ γ) (i j) :
    vcat A B (.inr i) j = B i j := rfl

/-- Horizontal concatenation. -/
def hcat (A : QMat γ ι) (B : QMat γ κ) : QMat γ (ι ⊕ κ) :=
  of (fun i => Sum.elim (A i) (B i)) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s ∪ s', t.disjSum t', ?_⟩
    rintro i (j|j) p
    · rw [Sum.elim_inl] at p
      exact ⟨Finset.mem_union_left _ (h p).1, Finset.inl_mem_disjSum.mpr (h p).2⟩
    · rw [Sum.elim_inr] at p
      exact ⟨Finset.mem_union_right _ (h' p).1, Finset.inr_mem_disjSum.mpr (h' p).2⟩)

@[simp] theorem hcat_inl (A : QMat γ ι) (B : QMat γ κ) (i j) :
    hcat A B i (.inl j) = A i j := rfl

@[simp] theorem hcat_inr (A : QMat γ ι) (B : QMat γ κ) (i j) :
    hcat A B i (.inr j) = B i j := rfl

def top (A : QMat (ι ⊕ κ) γ) : QMat ι γ :=
  of (fun i j => A (.inl i) j) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s.toLeft, t, fun _ _ h' =>
      ⟨Finset.mem_toLeft.mpr (h h').1, (h h').2⟩⟩

@[simp] theorem top_apply (A : QMat (ι ⊕ κ) γ) (i j) :
    A.top i j = A (.inl i) j := rfl

@[simp] theorem top_vcat (A : QMat ι γ) (B : QMat κ γ) :
    (vcat A B).top = A := rfl

def bot (A : QMat (ι ⊕ κ) γ) : QMat κ γ :=
  of (fun i j => A (.inr i) j) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s.toRight, t, fun _ _ h' =>
      ⟨Finset.mem_toRight.mpr (h h').1, (h h').2⟩⟩

@[simp] theorem bot_apply (A : QMat (ι ⊕ κ) γ) (i j) :
    A.bot i j = A (.inr i) j := rfl

@[simp] theorem bot_vcat (A : QMat ι γ) (B : QMat κ γ) :
    (vcat A B).bot = B := rfl

def left (A : QMat γ (ι ⊕ κ)) : QMat γ ι :=
  of (fun i j => A i (.inl j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t.toLeft, fun _ _ h' =>
      ⟨(h h').1, Finset.mem_toLeft.mpr (h h').2⟩⟩

@[simp] theorem left_apply (A : QMat γ (ι ⊕ κ)) (i j) :
    A.left i j = A i (.inl j) := rfl

@[simp] theorem left_hcat (A : QMat γ ι) (B : QMat γ κ) :
    (hcat A B).left = A := rfl

def right (A : QMat γ (ι ⊕ κ)) : QMat γ κ :=
  of (fun i j => A i (.inr j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t.toRight, fun _ _ h' =>
      ⟨(h h').1, Finset.mem_toRight.mpr (h h').2⟩⟩

@[simp] theorem right_apply (A : QMat γ (ι ⊕ κ)) (i j) :
    A.right i j = A i (.inr j) := rfl

@[simp] theorem right_hcat (A : QMat γ ι) (B : QMat γ κ) :
    (hcat A B).right = B := rfl

@[simp] theorem vcat_top_bot (A : QMat (ι ⊕ κ) γ) : vcat A.top A.bot = A :=
  ext (by rintro (i|i) j <;> rfl)

@[simp] theorem hcat_left_right (A : QMat γ (ι ⊕ κ)) : hcat A.left A.right = A :=
  ext (by rintro i (j|j) <;> rfl)

/-- Two-by-two block matrix; order upper left, upper right, lower left, lower right. -/
def block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    QMat (ι ⊕ κ) (γ ⊕ δ) :=
  vcat (hcat A B) (hcat C D)

@[simp] theorem block_inl_inl (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inl i) (.inl j) = A i j := rfl

@[simp] theorem block_inl_inr (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inl i) (.inr j) = B i j := rfl

@[simp] theorem block_inr_inl (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inr i) (.inl j) = C i j := rfl

@[simp] theorem block_inr_inr (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ)
    (i j) : block A B C D (.inr i) (.inr j) = D i j := rfl

@[simp] theorem adj_vcat (A : QMat ι γ) (B : QMat κ γ) :
    (vcat A B).adj = hcat A.adj B.adj :=
  ext (by rintro i (j|j) <;> rfl)

@[simp] theorem adj_hcat (A : QMat γ ι) (B : QMat γ κ) :
    (hcat A B).adj = vcat A.adj B.adj :=
  ext (by rintro (i|i) j <;> rfl)

@[simp] theorem adj_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).adj = block A.adj C.adj B.adj D.adj :=
  ext (by rintro (i|i) (j|j) <;> rfl)

@[simp] theorem left_adj (A : QMat (ι ⊕ κ) γ) : A.adj.left = A.top.adj := rfl

@[simp] theorem top_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).top = hcat A B :=
  rfl

@[simp] theorem right_adj (A : QMat (ι ⊕ κ) γ) : A.adj.right = A.bot.adj := rfl

@[simp] theorem bot_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).bot = hcat C D :=
  rfl

@[simp] theorem top_adj (A : QMat γ (ι ⊕ κ)) : A.adj.top = A.left.adj := rfl

@[simp] theorem left_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).left = vcat A C :=
  ext (by rintro (i|i) j <;> rfl)

@[simp] theorem bot_adj (A : QMat γ (ι ⊕ κ)) : A.adj.bot = A.right.adj := rfl

@[simp] theorem right_block (A : QMat ι γ) (B : QMat ι δ) (C : QMat κ γ) (D : QMat κ δ) :
    (block A B C D).right = vcat B D :=
  ext (by rintro (i|i) j <;> rfl)

end QMat

namespace HMat

/-- Hermitian block matrix with diagonal blocks `A`, `C` and upper-right block `B`. -/
def block (A : HMat ι) (B : QMat ι κ) (C : HMat κ) : HMat (ι ⊕ κ) :=
  ⟨QMat.block A.mat B B.adj C.mat, by simp⟩

@[simp] theorem mat_block (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (block A B C).mat = QMat.block A.mat B B.adj C.mat := rfl

/-- Augment by a column/row and a last diagonal entry. -/
def aug (A : HMat ι) (b : QCol ι) (c : ℝ) : HMat (ι ⊕ Unit) :=
  block A b (scalar c)

@[simp] theorem mat_aug (A : HMat ι) (b : QCol ι) (c : ℝ) :
    (aug A b c).mat = QMat.block A.mat b b.adj (QMat.scalar c) := rfl

variable (M : HMat (ι ⊕ κ))

/-- Upper left block. -/
def ul : HMat ι :=
  ⟨M.mat.top.left, QMat.ext (fun _ _ => M.star_apply _ _)⟩

/-- Upper right block. -/
def ur : QMat ι κ := M.mat.top.right

/-- Lower right block. -/
def lr : HMat κ :=
  ⟨M.mat.bot.right, QMat.ext (fun _ _ => M.star_apply _ _)⟩

@[simp] theorem mat_ul : M.ul.mat = M.mat.top.left := rfl

theorem ur_def : M.ur = M.mat.top.right := rfl

@[simp] theorem ur_apply (i j) : M.ur i j = M (.inl i) (.inr j) := rfl

@[simp] theorem mat_lr : M.lr.mat = M.mat.bot.right := rfl

theorem adj_ur : M.ur.adj = M.mat.bot.left :=
  QMat.ext (fun _ _ => M.star_apply _ _)

@[simp] theorem block_parts : block M.ul M.ur M.lr = M := by
  apply ext
  rw [mat_block, mat_ul, mat_lr, adj_ur]
  apply QMat.ext
  rintro (i|i) (j|j) <;> rfl

variable (A : HMat ι) (B : QMat ι κ) (C : HMat κ)

@[simp] theorem ul_block : (block A B C).ul = A := rfl

@[simp] theorem ur_block : (block A B C).ur = B := rfl

@[simp] theorem lr_block : (block A B C).lr = C := rfl

@[simp] theorem block_inj (A' : HMat ι) (B' : QMat ι κ) (C' : HMat κ) :
    block A B C = block A' B' C' ↔ A = A' ∧ B = B' ∧ C = C' := by
  constructor
  · intro h
    exact ⟨congrArg ul h, congrArg ur h, congrArg lr h⟩
  rintro ⟨rfl, rfl, rfl⟩
  rfl

end HMat

end OAI.NumberTheory.BSD.RADCOM
