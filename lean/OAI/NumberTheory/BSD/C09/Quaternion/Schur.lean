module
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import OAI.NumberTheory.BSD.C09.Quaternion.SchurDefs

/-!
# Schur complements of quaternionic Hermitian matrices

Here we eliminate a positive definite block. The order characterization
`le_schur_iff` yields monotonicity and iteration. In particular these
identities do not require the full matrix to be positive.

See also `SchurInv` for inverse/block identities; `SchurDet` for determinants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

open Function Sum

namespace OAI.NumberTheory.BSD.QHerm

variable {ι κ η : Type*}

section Blocks
variable (A A' : QHerm κ) (B B' : Matrix κ η ℍ) (C C' : QHerm η)

/-- Display a submatrix as four blocks. -/
theorem submatrix_elim (D : QHerm ι) (f : κ → ι) (g : η → ι) :
    D.submatrix (Sum.elim f g) = block (D.submatrix f) (D.off f g) (D.submatrix g) := by
  ext (x|x) (y|y) : 2 <;> simp

theorem asBlock (D : QHerm (κ ⊕ η)) :
    D = block (D.submatrix inl) (D.off inl inr) (D.submatrix inr) := by
  rw [← submatrix_elim]; simp

theorem block_add :
    (A + A').block (B + B') (C + C') = A.block B C + A'.block B' C' := by
  ext (x|x) (y|y) : 2 <;> simp

theorem block_sub :
    (A - A').block (B - B') (C - C') = A.block B C - A'.block B' C' := by
  ext (x|x) (y|y) : 2 <;> simp

theorem block_smul (t : ℝ) :
    (t • A).block (t • B) (t • C) = t • A.block B C := by
  ext (x|x) (y|y) : 2 <;> simp

theorem block_swap :
    (A.block B C).submatrix Sum.swap = C.block Bᴴ A := by
  ext (x|x) (y|y) : 2 <;> simp

theorem block_one [DecidableEq κ] [DecidableEq η] :
    block 1 0 1 = (1 : QHerm (κ ⊕ η)) := by apply ext; simp [Matrix.fromBlocks_one]

theorem block_diagonal [DecidableEq κ] [DecidableEq η] (d : κ → ℝ) (e : η → ℝ) :
    block (diagonal d) 0 (diagonal e) = diagonal (Sum.elim d e) := by
  ext (x|x) (y|y) : 2 <;> simp [Matrix.diagonal_apply]

theorem block_rankOne (x : QCol κ) (y : QCol η) :
    block (rankOne x) (x * yᴴ) (rankOne y) = rankOne (Matrix.fromRows x y) := by
  ext (i|i) (j|j) : 2 <;> simp [Matrix.mul_apply]

variable [Fintype κ] [Fintype η]

theorem eval_block_zero (x : QCol κ) (y : QCol η) :
    (A.block 0 C).eval (Matrix.fromRows x y) = A.eval x + C.eval y := by
  simp [eval, Matrix.fromBlocks_mul_fromRows, Matrix.frobenius_inner, Fintype.sum_sum_type]

variable {A C}

theorem block_zero_nonneg : 0 ≤ A.block 0 C ↔ 0 ≤ A ∧ 0 ≤ C := by
  refine ⟨fun h => ⟨submatrix_nonneg h inl, submatrix_nonneg h inr⟩, fun ⟨ha,hc⟩ => ?_⟩
  rw [nonneg_iff] at ha hc ⊢
  intro x
  rw [← Matrix.fromRows_toRows x, eval_block_zero]
  exact add_nonneg (ha _) (hc _)

theorem block_zero_pd : (A.block 0 C).PD ↔ A.PD ∧ C.PD := by
  refine ⟨fun h => ⟨h.submatrix (f := inl) inl_injective, h.submatrix (f := inr) inr_injective⟩, fun ⟨ha,hc⟩ => ?_⟩
  intro x hx
  rw [← Matrix.fromRows_toRows x, eval_block_zero]
  rcases eq_or_ne x.toRows₁ 0 with h|h
  · rw [h, eval_zero_vec, zero_add]
    apply hc
    intro h'
    apply hx
    rw [← Matrix.fromRows_toRows x, h, h']
    ext (i|i) j : 1 <;> rfl
  · exact add_pos_of_pos_of_nonneg (ha _ h) (nonneg_iff.mp hc.nonneg _)

theorem block_le_block : A.block B C ≤ A'.block B C' ↔ A ≤ A' ∧ C ≤ C' := by
  rw [← sub_nonneg, ← block_sub, sub_self, block_zero_nonneg, sub_nonneg, sub_nonneg]

end Blocks

variable [Fintype κ] [Fintype η]

section Factor
variable [DecidableEq κ] [DecidableEq η]

omit [Fintype κ] [Fintype η] in
/-- Unit lower triangular block matrix. -/
def shear (X : Matrix η κ ℍ) : Matrix (κ ⊕ η) (κ ⊕ η) ℍ :=
  Matrix.fromBlocks 1 0 X 1

theorem shear_mul (X Y : Matrix η κ ℍ) : shear X * shear Y = shear (X + Y) := by
  simp [shear, Matrix.fromBlocks_multiply]

omit [Fintype κ] [Fintype η] in
theorem shear_zero : shear (0 : Matrix η κ ℍ) = 1 := Matrix.fromBlocks_one

theorem isUnit_shear (X : Matrix η κ ℍ) : IsUnit (shear X) :=
  isUnit_iff_exists.mpr ⟨shear (-X), by simp [shear_mul, shear_zero]⟩

theorem cong_shear (A : QHerm κ) (C : QHerm η) (X : Matrix η κ ℍ) :
    (A.block 0 C).cong (shear X) = A.block (A.m * Xᴴ) (A.cong X + C) := by
  apply ext
  simp [shear, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

variable {A : QHerm κ} {D : QHerm ι} {f : κ → ι}

theorem block_factor (ha : IsUnit A.m) (B : Matrix κ η ℍ) (C : QHerm η) :
    A.block B C =
      (A.block 0 (C - A⁻¹.cong Bᴴ)).cong (shear (Bᴴ * A⁻¹.m)) := by
  have hz : A.cong A⁻¹.m = A⁻¹ := by
    apply ext
    rw [cong_m, herm, inv_m, Ring.inverse_mul_cancel _ ha, Matrix.one_mul]
  rw [cong_shear, ← cong_cong, hz, add_sub_cancel, Matrix.conjTranspose_mul, herm,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, inv_m, Ring.mul_inverse_cancel _ ha,
    Matrix.one_mul]

theorem schur_factor (h : IsUnit (D.submatrix f).m) (g : η → ι) :
    D.submatrix (Sum.elim f g) =
      ((D.submatrix f).block 0 (D.schur f g)).cong
        (shear (D.off g f * (D.submatrix f)⁻¹.m)) := by
  rw [submatrix_elim, block_factor h, off_conjTranspose, schur_eq]

end Factor

section Positivity

variable {D : QHerm ι} {f : κ → ι} {g : η → ι}

theorem submatrix_pd_iff_schur :
    (D.submatrix (Sum.elim f g)).PD ↔
      (D.submatrix f).PD ∧ (D.schur f g).PD := by
  classical
  by_cases ha : (D.submatrix f).PD
  · rw [schur_factor ha.isUnit, cong_pd_iff (isUnit_shear _), block_zero_pd]
  · constructor
    · intro hp
      exact (ha (hp.submatrix (f := inl) inl_injective)).elim
    · exact fun h => (ha h.1).elim

theorem submatrix_nonneg_iff_schur (ha : (D.submatrix f).PD) :
    0 ≤ D.submatrix (Sum.elim f g) ↔ 0 ≤ D.schur f g := by
  classical
  rw [schur_factor ha.isUnit, cong_nonneg_iff (isUnit_shear _), block_zero_nonneg,
    and_iff_right ha.nonneg]

section
variable [Fintype ι]

/-- Positive definiteness criterion, for a partition of the indices. -/
theorem pd_iff_schur (h : Bijective (Sum.elim f g)) :
    D.PD ↔ (D.submatrix f).PD ∧ (D.schur f g).PD := by
  rw [← submatrix_pd_iff h, submatrix_pd_iff_schur]

theorem PD.schur (hd : D.PD) (h : Injective (Sum.elim f g)) : (D.schur f g).PD :=
  (submatrix_pd_iff_schur.mp (hd.submatrix h)).2

theorem pd_iff_schur_of_pd (h : Bijective (Sum.elim f g)) (ha : (D.submatrix f).PD) :
    D.PD ↔ (D.schur f g).PD := by rw [pd_iff_schur h, and_iff_right ha]

theorem nonneg_iff_schur (h : Surjective (Sum.elim f g)) (ha : (D.submatrix f).PD) :
    0 ≤ D ↔ 0 ≤ D.schur f g := by rw [← submatrix_nonneg_iff h, submatrix_nonneg_iff_schur ha]

end

variable {A : QHerm κ} {B : Matrix κ η ℍ} {C : QHerm η}

omit [Fintype κ] [Fintype η] in
theorem bij_lr : Bijective (Sum.elim inl inr : κ ⊕ η → κ ⊕ η) := by simp [bijective_id]

omit [Fintype κ] [Fintype η] in
theorem bij_rl : Bijective (Sum.elim inr inl : κ ⊕ η → η ⊕ κ) :=
  (Equiv.sumComm _ _).bijective

theorem block_pd_iff_left [DecidableEq κ] :
    (A.block B C).PD ↔ A.PD ∧ (C - A⁻¹.cong Bᴴ).PD := by
  rw [pd_iff_schur bij_lr, schur_block_inl]
  rfl

theorem block_pd_iff_right [DecidableEq η] :
    (A.block B C).PD ↔ C.PD ∧ (A - C⁻¹.cong B).PD := by
  rw [pd_iff_schur bij_rl, schur_block_inr]
  rfl

theorem block_nonneg_iff_left [DecidableEq κ] (ha : A.PD) :
    0 ≤ A.block B C ↔ A⁻¹.cong Bᴴ ≤ C := by
  rw [nonneg_iff_schur (D := A.block B C) bij_lr.surjective ha, schur_block_inl, sub_nonneg]

theorem block_nonneg_iff_right [DecidableEq η] (hc : C.PD) :
    0 ≤ A.block B C ↔ C⁻¹.cong B ≤ A := by
  rw [nonneg_iff_schur (D := A.block B C) bij_rl.surjective hc, schur_block_inr, sub_nonneg]

section Min

/-- Maximal form on the retained indices bounded by the joint form. -/
theorem le_schur_iff (ha : (D.submatrix f).PD) :
    C ≤ D.schur f g ↔ block 0 0 C ≤ D.submatrix (Sum.elim f g) := by
  classical
  rw [schur_eq, le_sub_comm, submatrix_elim, ← sub_nonneg (a := block ..),
    ← block_sub, sub_zero, sub_zero, block_nonneg_iff_left ha, off_conjTranspose]

theorem pd_schur_sub_iff (ha : (D.submatrix f).PD) :
    (D.schur f g - C).PD ↔ (D.submatrix (Sum.elim f g) - block 0 0 C).PD := by
  classical
  rw [submatrix_elim, ← block_sub, sub_zero, sub_zero, block_pd_iff_left,
    and_iff_right ha, off_conjTranspose, schur_eq, sub_right_comm]

theorem le_schur (ha : (D.submatrix f).PD) :
    block 0 0 (D.schur f g) ≤ D.submatrix (Sum.elim f g) :=
  (le_schur_iff ha).mp le_rfl

theorem schur_le_submatrix (ha : 0 ≤ D.submatrix f) :
    D.schur f g ≤ D.submatrix g := by
  classical
  rw [schur_eq]
  exact sub_le_self _ (cong_nonneg (inv_nonneg ha) _)

theorem schur_mono [Fintype ι] {E : QHerm ι}
    (ha : (D.submatrix f).PD) (h : D ≤ E) (g : η → ι) :
    D.schur f g ≤ E.schur f g := by
  rw [le_schur_iff (ha.mono (submatrix_le h f))]
  exact (le_schur ha).trans (submatrix_le h _)

theorem pd_schur_sub_schur [Fintype ι] {E : QHerm ι} (h : Injective (Sum.elim f g))
    (ha : (D.submatrix f).PD) (he : (E - D).PD) :
    (E.schur f g - D.schur f g).PD := by
  rw [pd_schur_sub_iff (ha.mono (submatrix_le (sub_nonneg.mp he.nonneg) f))]
  apply (he.submatrix h).mono
  rw [submatrix_sub]
  exact sub_le_sub_left (le_schur ha) _

end Min

end Positivity

section InvOrder
variable [DecidableEq κ] {D E : QHerm κ}

theorem inv_le_inv_iff (hd : D.PD) (he : E.PD) : D⁻¹ ≤ E⁻¹ ↔ E ≤ D := by
  have h₁ := block_nonneg_iff_left hd (B := 1) (C := E⁻¹)
  have h₂ := block_nonneg_iff_right he.inv (A := D) (B := 1)
  simpa [he.inv_inv] using h₁.symm.trans h₂

theorem inv_anti (hd : D.PD) (h : D ≤ E) : E⁻¹ ≤ D⁻¹ :=
  (inv_le_inv_iff (hd.mono h) hd).mpr h

theorem pd_inv_sub_inv_iff (hd : D.PD) (he : E.PD) :
    (D⁻¹ - E⁻¹).PD ↔ (E - D).PD := by
  have h₁ := block_pd_iff_left (A := E) (B := 1) (C := D⁻¹)
  have h₂ := block_pd_iff_right (A := E) (B := 1) (C := D⁻¹)
  simpa [hd.inv_inv, he, hd.inv] using h₁.symm.trans h₂

theorem pd_inv_sub_inv (hd : D.PD) (h : (E - D).PD) :
    (D⁻¹ - E⁻¹).PD :=
  (pd_inv_sub_inv_iff hd (hd.mono (sub_nonneg.mp h.nonneg))).mpr h

end InvOrder

section Aug

variable {A : QHerm κ} {x : QCol κ} {c : ℝ}

omit [Fintype κ] in
theorem schur_aug_right (A : QHerm κ) (x : QCol κ) (c : ℝ) :
    (A.aug x c).schur inr inl = A - c⁻¹ • rankOne x := by
  rw [aug, schur_block_inr, inv_scalar, cong_scalar]

theorem aug_pd_iff_right :
    (A.aug x c).PD ↔ 0 < c ∧ (A - c⁻¹ • rankOne x).PD := by
  rw [aug, block_pd_iff_right, scalar_pd, inv_scalar, cong_scalar]

theorem aug_nonneg_iff_right (hc : 0 < c) :
    0 ≤ A.aug x c ↔ c⁻¹ • rankOne x ≤ A := by
  rw [aug, block_nonneg_iff_right (scalar_pd.mpr hc), inv_scalar, cong_scalar]

variable [DecidableEq κ]

theorem schur_aug_left (A : QHerm κ) (x : QCol κ) (c : ℝ) :
    (A.aug x c).schur inl inr = scalar (c - A⁻¹.eval x) := by
  rw [aug, schur_block_inl, cong_col]
  simp only [scalar_eq_smul, sub_smul]

theorem aug_pd_iff_left : (A.aug x c).PD ↔ A.PD ∧ A⁻¹.eval x < c := by
  rw [pd_iff_schur bij_lr, schur_aug_left, scalar_pd, sub_pos]
  rfl

theorem aug_nonneg_iff_left (ha : A.PD) :
    0 ≤ A.aug x c ↔ A⁻¹.eval x ≤ c := by
  rw [aug, block_nonneg_iff_left ha, cong_col, scalar_le_scalar]

end Aug

section Iterate

variable {σ τ : Type*} [Fintype σ]
variable {D : QHerm ι} {f : κ → ι} {g : η → ι}

/-- Two eliminations as one. -/
theorem schur_elim (h : (D.submatrix (Sum.elim f g)).PD) (k : σ → ι) :
    D.schur (Sum.elim f g) k = (D.schur f (Sum.elim g k)).schur inl inr := by
  obtain ⟨hf, hg⟩ := submatrix_pd_iff_schur.mp h
  have hg' : ((D.schur f (Sum.elim g k)).submatrix inl).PD := by
    rw [submatrix_schur]; exact hg
  apply eq_of_forall_le_iff
  intro C
  rw [le_schur_iff h, le_schur_iff hg', Sum.elim_inl_inr, submatrix_id, le_schur_iff hf,
      ← submatrix_le_iff (Equiv.sumAssoc κ η σ).surjective]

  rw [submatrix_submatrix, show (Sum.elim f (Sum.elim g k)) ∘ Equiv.sumAssoc .. =
    Sum.elim (Sum.elim f g) k by ext ((i|i)|i) : 1 <;> rfl]
  rw [show (block 0 0 (block 0 0 C)).submatrix (Equiv.sumAssoc κ η σ) = block 0 0 C by
    ext ((i|i)|i) ((j|j)|j) : 2 <;> simp]

theorem schur_schur {e : τ → ι} {g : η → τ}
    (h : (D.submatrix (Sum.elim f (e ∘ g))).PD) (k : σ → τ) :
    (D.schur f e).schur g k = D.schur (Sum.elim f (e ∘ g)) (e ∘ k) := by
  rw [schur_elim h, show Sum.elim (e ∘ g) (e ∘ k) = e ∘ Sum.elim g k by
    ext (i|i) : 1 <;> rfl, ← submatrix_schur, schur_submatrix]
  rfl

theorem schur_schur' {e : τ → ι} {g : η → τ}
    (hf : (D.submatrix f).PD) (hg : ((D.schur f e).submatrix g).PD) (k : σ → τ) :
    (D.schur f e).schur g k = D.schur (Sum.elim f (e ∘ g)) (e ∘ k) :=
  schur_schur (submatrix_pd_iff_schur.mpr ⟨hf, submatrix_schur D f e g ▸ hg⟩) k

end Iterate

section
variable [Fintype ι] {D : QHerm ι} {f : κ → ι}

theorem continuousAt_schur_of_unit [DecidableEq κ]
    (hf : IsUnit (D.submatrix f).m) (g : η → ι) :
    ContinuousAt (fun A : QHerm ι => A.schur f g) D := by
  simp_rw [schur_eq]
  have : ContinuousAt (fun A : QHerm ι => (A.submatrix f)⁻¹) D :=
    (continuousAt_inv hf).comp (f := (submatrix · f)) (continuous_submatrix _).continuousAt
  fun_prop

theorem continuousAt_schur (hf : (D.submatrix f).PD) (g : η → ι) :
    ContinuousAt (fun A : QHerm ι => A.schur f g) D := by
  classical
  exact continuousAt_schur_of_unit hf.isUnit g

end
end OAI.NumberTheory.BSD.QHerm
