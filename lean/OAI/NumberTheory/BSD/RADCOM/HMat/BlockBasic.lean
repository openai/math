module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockAlgebra
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock

/-!
# Using block operations

Algebra, continuity, entries and positivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ γ δ : Type}

namespace QMat

theorem vcat_mul (A : QMat ι γ) (B : QMat κ γ) (C : QMat γ δ) :
    vcat A B * C = vcat (A * C) (B * C) := by hblock

theorem mul_hcat (A : QMat δ γ) (B : QMat γ ι) (C : QMat γ κ) :
    A * hcat B C = hcat (A * B) (A * C) := by hblock

theorem hcat_mul_vcat (A : QMat γ ι) (B : QMat γ κ)
    (C : QMat ι δ) (D : QMat κ δ) :
    hcat A B * vcat C D = A * C + B * D := by hblock

theorem norm_sq_vcat (A : QMat ι γ) (B : QMat κ γ) :
    ‖vcat A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← tr_adj_mul_self, adj_vcat, hcat_mul_vcat]
  simp

theorem norm_sq_hcat (A : QMat γ ι) (B : QMat γ κ) :
    ‖hcat A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [← norm_adj, adj_hcat, norm_sq_vcat, norm_adj, norm_adj]

/-- Helper for concatenation equivalences. -/
def concatEquiv {E F G : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (e : (E × F) ≃ₗ[ℝ] G)
    (h : ∀ x, ‖e x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) :
    (E × F) ≃L[ℝ] G :=
  e.toContinuousLinearEquivOfBounds 2 1
    (fun x => by
      have h1 : ‖x.1‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
      have h2 : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [h x, h1, h2, _root_.sq_nonneg ‖x‖])
    (fun y => by
      have h' := h (e.symm y)
      rw [e.apply_symm_apply] at h'
      rw [Prod.norm_def, _root_.one_mul]
      apply max_le <;> apply le_of_sq_le_sq _ (norm_nonneg _)
      · rw [h']; exact le_add_of_nonneg_right (by positivity)
      · rw [h']; exact le_add_of_nonneg_left (by positivity))

def vcatL : (QMat ι γ × QMat κ γ) ≃L[ℝ] QMat (ι ⊕ κ) γ :=
  concatEquiv
    { toFun := fun x => vcat x.1 x.2
      invFun := fun A => (A.top, A.bot)
      left_inv := fun _ => rfl
      right_inv := vcat_top_bot
      map_add' := by intro x y; hblock; exact ⟨rfl, rfl⟩
      map_smul' := by intro t x; hblock; exact ⟨rfl, rfl⟩ }
    (fun _ => norm_sq_vcat ..)

@[simp] theorem vcatL_apply (x : QMat ι γ × QMat κ γ) :
    vcatL x = vcat x.1 x.2 := rfl

@[simp] theorem vcatL_symm_apply (A : QMat (ι ⊕ κ) γ) :
    vcatL.symm A = (A.top, A.bot) := rfl

@[fun_prop] theorem continuous_vcat :
    Continuous (fun x : QMat ι γ × QMat κ γ => vcat x.1 x.2) := vcatL.continuous

@[fun_prop] theorem continuous_top :
    Continuous (top : QMat (ι ⊕ κ) γ → QMat ι γ) :=
  vcatL.symm.continuous.fst

@[fun_prop] theorem continuous_bot :
    Continuous (bot : QMat (ι ⊕ κ) γ → QMat κ γ) :=
  vcatL.symm.continuous.snd

def hcatL : (QMat γ ι × QMat γ κ) ≃L[ℝ] QMat γ (ι ⊕ κ) :=
  concatEquiv
    { toFun := fun x => hcat x.1 x.2
      invFun := fun A => (A.left, A.right)
      left_inv := fun _ => rfl
      right_inv := hcat_left_right
      map_add' := by intro x y; hblock; exact ⟨rfl, rfl⟩
      map_smul' := by intro t x; hblock; exact ⟨rfl, rfl⟩ }
    (fun _ => norm_sq_hcat ..)

@[simp] theorem hcatL_apply (x : QMat γ ι × QMat γ κ) :
    hcatL x = hcat x.1 x.2 := rfl

@[simp] theorem hcatL_symm_apply (A : QMat γ (ι ⊕ κ)) :
    hcatL.symm A = (A.left, A.right) := rfl

@[fun_prop] theorem continuous_hcat :
    Continuous (fun x : QMat γ ι × QMat γ κ => hcat x.1 x.2) := hcatL.continuous

@[fun_prop] theorem continuous_left :
    Continuous (left : QMat γ (ι ⊕ κ) → QMat γ ι) :=
  hcatL.symm.continuous.fst

@[fun_prop] theorem continuous_right :
    Continuous (right : QMat γ (ι ⊕ κ) → QMat γ κ) :=
  hcatL.symm.continuous.snd

@[fun_prop] theorem continuous_block :
    Continuous (fun x : QMat ι γ × QMat ι δ × QMat κ γ × QMat κ δ =>
      block x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold block
  fun_prop

theorem select_inl_mul [Finite ι] (A : QMat (ι ⊕ κ) γ) :
    select (Sum.inl : ι → ι ⊕ κ) * A = A.top := by
  exact ext (by simp)

theorem select_inr_mul [Finite κ] (A : QMat (ι ⊕ κ) γ) :
    select (Sum.inr : κ → ι ⊕ κ) * A = A.bot := by
  exact ext (by simp)

theorem mul_select_inl_adj [Finite ι] (A : QMat γ (ι ⊕ κ)) :
    A * (select (Sum.inl : ι → ι ⊕ κ)).adj = A.left :=
  ext (by simp)

theorem mul_select_inr_adj [Finite κ] (A : QMat γ (ι ⊕ κ)) :
    A * (select (Sum.inr : κ → ι ⊕ κ)).adj = A.right :=
  ext (by simp)

section Entries
variable {S : Type} [SetLike S ℍ] {R : S}

theorem entriesIn_vcat {A : QMat ι γ} {B : QMat κ γ} :
    (vcat A B).EntriesIn R ↔ A.EntriesIn R ∧ B.EntriesIn R := by
  constructor
  · exact fun h => ⟨fun i j => h (.inl i) j, fun i j => h (.inr i) j⟩
  rintro ⟨h, h'⟩ (i|i) j
  · exact h i j
  · exact h' i j

theorem entriesIn_hcat {A : QMat γ ι} {B : QMat γ κ} :
    (hcat A B).EntriesIn R ↔ A.EntriesIn R ∧ B.EntriesIn R := by
  constructor
  · exact fun h => ⟨fun i j => h i (.inl j), fun i j => h i (.inr j)⟩
  rintro ⟨h, h'⟩ i (j|j)
  · exact h i j
  · exact h' i j

theorem entriesIn_block {A : QMat ι γ} {B : QMat ι δ} {C : QMat κ γ} {D : QMat κ δ} :
    (block A B C D).EntriesIn R ↔
    A.EntriesIn R ∧ B.EntriesIn R ∧ C.EntriesIn R ∧ D.EntriesIn R := by
  rw [block, entriesIn_vcat, entriesIn_hcat, entriesIn_hcat, and_assoc]

end Entries

theorem vcat_eq_zero (A : QMat ι γ) (B : QMat κ γ) :
    vcat A B = 0 ↔ A = 0 ∧ B = 0 :=
  (eq_iff_top_bot ..)

end QMat

namespace HMat

@[fun_prop] theorem continuous_ul :
    Continuous (ul : HMat (ι ⊕ κ) → HMat ι) := by
  rw [continuous_iff_mat]
  simp only [mat_ul]
  fun_prop

@[fun_prop] theorem continuous_lr :
    Continuous (lr : HMat (ι ⊕ κ) → HMat κ) := by
  rw [continuous_iff_mat]
  simp only [mat_lr]
  fun_prop

@[fun_prop] theorem continuous_ur :
    Continuous (ur : HMat (ι ⊕ κ) → QMat ι κ) := by
  unfold ur
  fun_prop

@[fun_prop] theorem continuous_block :
    Continuous (fun x : HMat ι × QMat ι κ × HMat κ =>
      block x.1 x.2.1 x.2.2) := by
  rw [continuous_iff_mat]
  simp only [mat_block]
  fun_prop

@[fun_prop] theorem continuous_aug :
    Continuous (fun x : HMat ι × QCol ι × ℝ => aug x.1 x.2.1 x.2.2) := by
  unfold aug
  fun_prop

theorem entriesIn_block {S : Type} [SetLike S ℍ] [StarMemClass S ℍ]
    {R : S} {A : HMat ι} {B : QMat ι κ} {C : HMat κ} :
    (block A B C).EntriesIn R ↔ A.EntriesIn R ∧ B.EntriesIn R ∧ C.EntriesIn R := by
  simp [EntriesIn, QMat.entriesIn_block]

theorem select_inl [Finite ι] (M : HMat (ι ⊕ κ)) :
    M.select Sum.inl = M.ul :=
  ext_apply (by simp)

theorem select_inr [Finite κ] (M : HMat (ι ⊕ κ)) :
    M.select Sum.inr = M.lr :=
  ext_apply (by simp)

theorem ul_quad (M : HMat (ι ⊕ κ)) (x) :
    M.ul.quad x = M.quad (QMat.vcat x 0) := by hblock

theorem lr_quad (M : HMat (ι ⊕ κ)) (x) :
    M.lr.quad x = M.quad (QMat.vcat 0 x) := by hblock

theorem ul_mono : Monotone (ul : HMat (ι ⊕ κ) → HMat ι) := by
  intro M N h x
  rw [ul_quad, ul_quad]; exact h _

theorem lr_mono : Monotone (lr : HMat (ι ⊕ κ) → HMat κ) := by
  intro M N h x
  rw [lr_quad, lr_quad]; exact h _

variable {M : HMat (ι ⊕ κ)}

theorem ul_nonneg (h : 0 ≤ M) : 0 ≤ M.ul := by
  rw [nonneg_iff]
  intro x
  rw [ul_quad]; exact quad_nonneg h _

theorem lr_nonneg (h : 0 ≤ M) : 0 ≤ M.lr := by
  rw [nonneg_iff]
  intro x
  rw [lr_quad]; exact quad_nonneg h _

theorem PosDef.ul (h : M.PosDef) : M.ul.PosDef := by
  intro x hx; rw [ul_quad]; apply h; simp [QMat.vcat_eq_zero, hx]

theorem PosDef.lr (h : M.PosDef) : M.lr.PosDef := by
  intro x hx; rw [lr_quad]; apply h; simp [QMat.vcat_eq_zero, hx]

variable {A : HMat ι} {C : HMat κ}

theorem block_zero_quad (A : HMat ι) (C : HMat κ) (x) :
    (block A 0 C).quad x = A.quad x.top + C.quad x.bot := by
  hblock
  rw [QMat.tr_add]

theorem block_zero_nonneg : 0 ≤ block A 0 C ↔ 0 ≤ A ∧ 0 ≤ C := by
  refine ⟨fun h => ⟨by simpa only [ul_block] using ul_nonneg h,
    by simpa only [lr_block] using lr_nonneg h⟩, ?_⟩
  rintro ⟨ha, hc⟩
  rw [nonneg_iff]; intro x
  rw [block_zero_quad]
  exact add_nonneg (quad_nonneg ha _) (quad_nonneg hc _)

theorem posDef_block_zero : (block A 0 C).PosDef ↔ A.PosDef ∧ C.PosDef := by
  refine ⟨fun h => ⟨h.ul, h.lr⟩, ?_⟩
  rintro ⟨ha, hc⟩ x hx
  rw [block_zero_quad]
  by_cases ht : x.top = 0
  · rw [ht, quad_zero, zero_add]
    apply hc
    exact fun hb => hx ((QMat.eq_iff_top_bot ..).mpr ⟨ht, hb⟩)
  exact add_pos_of_pos_of_nonneg (ha ht) (quad_nonneg hc.nonneg _)

theorem sub_block (A A' : HMat ι) (B B' : QMat ι κ) (C C' : HMat κ) :
    block A B C - block A' B' C' = block (A-A') (B-B') (C-C') := by
  hblock
  rw [QMat.adj_sub]

theorem block_le_block {A' : HMat ι} {C' : HMat κ} (B : QMat ι κ) :
    block A B C ≤ block A' B C' ↔ A ≤ A' ∧ C ≤ C' := by
  rw [← sub_nonneg, sub_block, sub_self, block_zero_nonneg, sub_nonneg, sub_nonneg]

theorem add_block (A A' : HMat ι) (B B' : QMat ι κ) (C C' : HMat κ) :
    block A B C + block A' B' C' = block (A+A') (B+B') (C+C') := by
  hblock
  rw [QMat.adj_add]

theorem smul_block (t : ℝ) (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    t • block A B C = block (t • A) (t • B) (t • C) := by
  hblock
  rw [QMat.adj_smul]

def blockL : (HMat ι × QMat ι κ × HMat κ) ≃L[ℝ] HMat (ι ⊕ κ) where
  toFun x := block x.1 x.2.1 x.2.2
  invFun X := (X.ul, X.ur, X.lr)
  left_inv _ := rfl
  right_inv := block_parts
  map_add' _ _ := (add_block ..).symm
  map_smul' _ _ := (smul_block ..).symm
  continuous_toFun := continuous_block
  continuous_invFun := by fun_prop

@[simp] theorem blockL_apply (x : HMat ι × QMat ι κ × HMat κ) :
    blockL x = block x.1 x.2.1 x.2.2 := rfl

@[simp] theorem blockL_symm_apply (X : HMat (ι ⊕ κ)) :
    blockL.symm X = (X.ul, X.ur, X.lr) := rfl

@[simp] theorem tr_block (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (block A B C).tr = A.tr + C.tr := by hblock

@[simp] theorem tr_aug (A : HMat ι) (b : QCol ι) (t : ℝ) :
    (aug A b t).tr = A.tr + t := by simp [aug]

theorem block_zero : block 0 0 0 = (0 : HMat (ι ⊕ κ)) := by hblock

theorem block_one [Finite ι] [Finite κ] :
    block 1 0 1 = (1 : HMat (ι ⊕ κ)) := by hblock

end HMat
end OAI.NumberTheory.BSD.RADCOM
