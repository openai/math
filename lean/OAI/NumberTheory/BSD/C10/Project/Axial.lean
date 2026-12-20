module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Axial

open scoped Matrix Matrix.Norms.Frobenius Quaternion
open Filter Sum QHerm

variable {ι κ : Type*} [DecidableEq κ]

def pre (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ) (S : QHerm κ) : QHerm (ι ⊕ κ) :=
  X.block C (c • 1 - S)

def post [Fintype κ] (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ) (S : QHerm κ) :
    QHerm (ι ⊕ κ) :=
  (X + S⁻¹.cong C).block (c • (C * S⁻¹.m)) (c ^ 2 • S⁻¹ - c • 1)

section Blocks

variable (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ) (S : QHerm κ)

@[simp] theorem pre_inl : (pre X c C S).submatrix inl = X := rfl
@[simp] theorem pre_off : (pre X c C S).off inl inr = C := rfl
@[simp] theorem pre_inr : (pre X c C S).submatrix inr = c • 1 - S := rfl

variable [Fintype κ]

@[simp] theorem post_inl : (post X c C S).submatrix inl = X + S⁻¹.cong C := rfl
@[simp] theorem post_off : (post X c C S).off inl inr = c • (C * S⁻¹.m) := rfl
@[simp] theorem post_inr : (post X c C S).submatrix inr = c ^ 2 • S⁻¹ - c • 1 := rfl

end Blocks

section Continuity
variable [Fintype ι] [Fintype κ]

@[fun_prop] theorem continuous_pre :
    Continuous (fun p : QHerm ι × ℝ × Matrix ι κ ℍ × QHerm κ =>
      pre p.1 p.2.1 p.2.2.1 p.2.2.2) := by unfold pre; fun_prop

end Continuity

section Identities

variable {η : Type*}

omit [DecidableEq κ] in
theorem adj_fromRows (X : Matrix ι η ℍ) (Y : Matrix κ η ℍ) :
    (Matrix.fromRows X Y)ᴴ = Matrix.fromCols Xᴴ Yᴴ := by
  ext _ (_|_) : 1 <;> rfl

omit [DecidableEq κ] in
theorem cong_fromRows [Fintype η] (Q : QHerm η) (X : Matrix ι η ℍ) (Y : Matrix κ η ℍ) :
    Q.cong (Matrix.fromRows X Y) = (Q.cong X).block (X * Q.m * Yᴴ) (Q.cong Y) := by
  apply ext
  rw [cong_m, Matrix.fromRows_mul, adj_fromRows, Matrix.fromRows_mul_fromCols, block_m,
    cong_m, cong_m]
  simp [Matrix.mul_assoc]

theorem pre_add_cong [Fintype η]
    (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ) (S : QHerm κ)
    (Q : QHerm η) (A : Matrix ι η ℍ) (B : Matrix κ η ℍ) :
    pre X c C S + Q.cong (Matrix.fromRows A B) =
      pre (X + Q.cong A) c (C + A * Q.m * Bᴴ) (S - Q.cong B) := by
  unfold pre
  rw [cong_fromRows, ← block_add, sub_add]

variable [Fintype ι] [Fintype κ]

theorem pre_mul (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ) (S : QHerm κ) :
    (pre X c C S).m * Matrix.fromRows 0 (1 : Matrix κ κ ℍ) =
      Matrix.fromRows C (c • 1 - S).m := by
  simp [pre, Matrix.fromBlocks_mul_fromRows]

/-- Residual formula. -/
theorem res_pre (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ) (S : QHerm κ) :
    c • 1 - (pre X c C S).cong (Matrix.fromRows 0 (1 : Matrix κ κ ℍ))ᴴ = S := by
  apply ext
  rw [sub_m, cong_m, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, pre_mul,
    adj_fromRows, Matrix.fromCols_mul_fromRows]
  simp

/-- Installation formula. -/
theorem up_pre (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ) {S : QHerm κ} (hS : S.PD) :
    pre X c C S + S⁻¹.cong ((pre X c C S).m * Matrix.fromRows 0 (1 : Matrix κ κ ℍ)) =
      post X c C S := by
  rw [pre_mul, cong_fromRows, pre, ← block_add, post]
  congr 1
  · rw [herm, Matrix.mul_assoc, sub_m, smul_m, one_m, Matrix.mul_sub, hS.inv_mul,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one,
      add_sub_cancel]
  apply ext
  rw [add_m, cong_m, herm, sub_m, Matrix.sub_mul]
  simp only [hS.mul_inv, Matrix.sub_mul, Matrix.mul_sub, smul_m, one_m, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, hS.inv_mul, smul_sub, smul_smul, sub_m, sq]
  abel

/-- Updated link. -/
theorem jet_mul [DecidableEq ι] (X : QHerm ι) (c : ℝ) (C : Matrix ι κ ℍ)
    {S : QHerm κ} (hS : S.PD) (A : Matrix ι η ℍ) (B : Matrix κ η ℍ) :
    (1 + (pre X c C S).m * (S⁻¹.cong (Matrix.fromRows 0 (1 : Matrix κ κ ℍ))).m)
      * Matrix.fromRows A B =
    Matrix.fromRows (A + C * (S⁻¹.m * B)) (c • (S⁻¹.m * B)) := by
  rw [Matrix.add_mul, Matrix.one_mul, cong_m, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    pre_mul, adj_fromRows, Matrix.mul_assoc, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.zero_mul,
    Matrix.one_mul, zero_add, Matrix.fromRows_mul]
  rw [Matrix.mul_assoc C, sub_m, Matrix.sub_mul, hS.mul_inv, smul_m, one_m,
    Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  ext (i|i) j : 1
  · rfl
  · simp

end Identities

variable [Fintype ι] [Fintype κ]

/-- For sufficiently large auxiliary diagonal, pre-installation is strictly above
any required floor restricting on the old block to the old floor. -/
theorem eventually_pre
    {Ω : Type*} [TopologicalSpace Ω] {K : Set Ω} (hK : IsCompact K)
    {X : Ω → QHerm ι} {C : Ω → Matrix ι κ ℍ} {S : Ω → QHerm κ}
    (hX : ContinuousOn X K) (hC : ContinuousOn C K) (hS : ContinuousOn S K)
    (F : QHerm (ι ⊕ κ)) (hok : ∀ x ∈ K, (X x - F.submatrix inl).PD) :
    ∀ᶠ c in atTop, ∀ x ∈ K, (pre (X x) c (C x) (S x) - F).PD := by
  classical
  let Q x := (X x - F.submatrix inl)⁻¹
  have hQ : ContinuousOn Q K := fun x hx =>
    (hok x hx).continuousAt_inv.comp_continuousWithinAt (f := fun x => X x - F.submatrix inl)
      ((hX x hx).sub continuousWithinAt_const)
  let g x := (C x - F.off inl inr)ᴴ
  let D x := S x + F.submatrix inr + (Q x).cong (g x)
  have hg : ContinuousOn g K := by unfold g; fun_prop
  have hcong := continuous_cong.comp_continuousOn (hQ.prodMk hg)
  have hD : ContinuousOn D K := by
    unfold D
    refine (hS.add continuousOn_const).add ?_
    exact hcong
  obtain ⟨b, hb⟩ := hK.bddAbove_image hD.norm
  filter_upwards [eventually_gt_atTop b] with c hc
  intro x hx
  rw [asBlock F, pre, ← block_sub, block_pd_iff_left, sub_sub _ (S x), sub_sub]
  refine ⟨hok x hx, ?_⟩
  have hlt : ‖D x‖ < c := lt_of_le_of_lt (hb ⟨x, hx, rfl⟩) hc
  change (c • 1 - D x).PD
  apply (pd_one.smul (sub_pos.mpr hlt)).mono
  rw [sub_smul]
  gcongr
  exact le_norm_smul _

end OAI.NumberTheory.BSD.C10.Axial
