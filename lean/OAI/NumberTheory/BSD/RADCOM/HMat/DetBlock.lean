module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Update
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
public import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Determinant in blocks and rank-one updates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ γ : Type} [Finite ι] [Finite κ]

namespace QMat

theorem gdet_eq_one_of_involution {A : QMat ι ι} (h : A * A = 1) :
    A.gdet = 1 := by
  have h' := congrArg gdet h
  rw [gdet_mul, gdet_one] at h'
  nlinarith [A.gdet_nonneg]

theorem gdet_block_diag (A : QMat ι ι) (D : QMat κ κ) :
    (A.block 0 0 D).gdet = A.gdet * D.gdet := by
  let e : (QCol ι × QCol κ) ≃ₗ[ℝ] QCol (ι ⊕ κ) := vcatL.toLinearEquiv
  have h : (A.block 0 0 D).colMap =
      e.toLinearMap ∘ₗ (A.colMap.prodMap D.colMap) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro X
    change (A.block 0 0 D) * X = (A * X.top).vcat (D * X.bot)
    hmat
  rw [gdet, h, LinearMap.det_conj, LinearMap.det_prodMap, abs_mul,
    Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (Real.sqrt_nonneg _)]
  rfl

theorem gdet_block_upper (A : QMat ι ι) (B : QMat ι κ) (D : QMat κ κ) :
    (A.block B 0 D).gdet = A.gdet * D.gdet := by
  let s := block (1 : QMat ι ι) 0 0 (-1 : QMat κ κ)
  let t := block (1 : QMat ι ι) B 0 (-1 : QMat κ κ)
  have e : A.block B 0 D =
      block (1 : QMat ι ι) 0 0 D * s * t * A.block 0 0 (1 : QMat κ κ) := by
    unfold s t; hmat
  have hs : s.gdet = 1 := gdet_eq_one_of_involution (by unfold s; hmat)
  have ht : t.gdet = 1 := gdet_eq_one_of_involution (by unfold t; hmat)
  rw [e, gdet_mul, gdet_mul, gdet_mul, hs, ht, gdet_block_diag, gdet_block_diag]
  simp [mul_comm]

theorem gdet_block_lower (A : QMat ι ι) (C : QMat κ ι) (D : QMat κ κ) :
    (A.block 0 C D).gdet = A.gdet * D.gdet := by
  rw [← gdet_adj, adj_block, adj_zero, gdet_block_upper, gdet_adj, gdet_adj]

theorem gdet_block {A : QMat ι ι} (ha : IsUnit A) (B : QMat ι κ) (C : QMat κ ι)
    (D : QMat κ κ) :
    (A.block B C D).gdet = A.gdet * (D - C * A⁻¹ * B).gdet := by
  have e : A.block B C D =
      block (1 : QMat ι ι) 0 (C * A⁻¹) (1 : QMat κ κ) *
        A.block B 0 (D - C * A⁻¹ * B) := by hmat [inv_mul ha]
  rw [e, gdet_mul, gdet_block_lower, gdet_block_upper, gdet_one, gdet_one]
  ring

theorem gdet_block' (A : QMat ι ι) (B : QMat ι κ) (C : QMat κ ι)
    {D : QMat κ κ} (hd : IsUnit D) :
    (A.block B C D).gdet = D.gdet * (A - B * D⁻¹ * C).gdet := by
  have e : A.block B C D =
      block (1 : QMat ι ι) (B * D⁻¹) 0 (1 : QMat κ κ) *
        block (A - B * D⁻¹ * C) 0 C D := by hmat [inv_mul hd]
  rw [e, gdet_mul, gdet_block_upper, gdet_block_lower, gdet_one, gdet_one]
  ring

@[simp] theorem inv_one : (1 : QMat ι ι)⁻¹ = 1 := inv_eq_of_mul_eq_one (one_mul _)

theorem gdet_add_mul {A : QMat ι ι} (ha : IsUnit A) (B : QMat ι κ) (C : QMat κ ι) :
    (A + B * C).gdet = A.gdet * (1 + C * A⁻¹ * B).gdet := by
  have h := gdet_block ha B (-C) 1
  rw [gdet_block' _ _ _ isUnit_one] at h
  simpa [neg_mul, mul_neg] using h

theorem vol_select {f : ι → κ} (hf : Function.Bijective f) :
    (select f).vol = 1 := by
  rw [← vol_adj _ (Nat.card_congr (Equiv.ofBijective f hf))]
  change ((select f).adj.adj * (select f).adj).gdet = 1
  rw [adj_adj, select_mul_adj hf.injective, gdet_one]

end QMat

namespace HMat

@[simp] theorem det_scalar (x : ℝ) : (scalar x).det = |x| := by
  simp [scalar_eq_smul, det_smul]

@[simp] theorem detP_scalar (x : ℝ) : (scalar x).detP = max x 0 := by
  simp only [detP, posDef_scalar, det_scalar]
  split
  · rw [max_eq_left (by linarith), abs_of_pos ‹_›]
  · rw [max_eq_right (by linarith)]

variable {A : HMat ι} {B : QMat ι κ} {C : HMat κ}

theorem det_block (h : IsUnit A.mat) (B : QMat ι κ) (C : HMat κ) :
    (A.block B C).det = A.det * (A.schur B C).det :=
  QMat.gdet_block h ..

theorem det_block' (h : IsUnit C.mat) (A : HMat ι) (B : QMat ι κ) :
    (A.block B C).det = C.det * (C.schur B.adj A).det := by
  rw [det, mat_block, QMat.gdet_block' _ _ _ h, det, det, mat_schur, QMat.adj_adj, mat_inv]

theorem det_block_diag (A : HMat ι) (C : HMat κ) :
    (A.block 0 C).det = A.det * C.det := by
  rw [det, mat_block, QMat.adj_zero, QMat.gdet_block_diag]
  rfl

theorem detP_block (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (A.block B C).detP = A.detP * (A.schur B C).detP := by
  by_cases ha : A.PosDef
  · by_cases hs : (A.schur B C).PosDef
    · rw [(posDef_block_iff.mpr ⟨ha, hs⟩).detP_eq, ha.detP_eq, hs.detP_eq, det_block ha.isUnit]
    · rw [detP_of_not_posDef hs, mul_zero, detP_eq_zero, posDef_block_iff]
      exact fun h => hs h.2
  · rw [detP_of_not_posDef ha, zero_mul, detP_eq_zero, posDef_block_iff]
    exact fun h => ha h.1

theorem det_select (A : HMat ι) (e : κ ≃ ι) : (A.select e).det = A.det := by
  rw [select, det_push _ _ (Nat.card_congr e.symm), QMat.vol_select e.bijective, mul_one]

theorem detP_select (A : HMat ι) (e : κ ≃ ι) : (A.select e).detP = A.detP := by
  rw [select, detP_push _ _ (Nat.card_congr e.symm), QMat.vol_select e.bijective, mul_one]

theorem detP_block' (A : HMat ι) (B : QMat ι κ) (C : HMat κ) :
    (A.block B C).detP = C.detP * (C.schur B.adj A).detP := by
  rw [← detP_select _ (Equiv.sumComm κ ι), select_sumComm_block, detP_block]

theorem detP_block_diag (A : HMat ι) (C : HMat κ) :
    (A.block 0 C).detP = A.detP * C.detP := by rw [detP_block, schur_zero]

theorem det_aug (h : IsUnit A.mat) (x : QCol ι) (y : ℝ) :
    (A.aug x y).det = A.det * |y - A⁻¹.quad x| := by
  rw [aug, det_block h, schur_scalar, det_scalar]

theorem detP_aug (A : HMat ι) (x : QCol ι) (y : ℝ) :
    (A.aug x y).detP = A.detP * max (y - A⁻¹.quad x) 0 := by
  rw [aug, detP_block, schur_scalar, detP_scalar]

theorem det_update (h : IsUnit A.mat) (x : QCol ι) (t : ℝ) :
    (A + t • x.cov).det = A.det * |1 + t * A⁻¹.quad x| := by
  rw [det, mat_add, mat_smul, mat_cov, ← QMat.smul_mul,
    QMat.gdet_add_mul h, QMat.mul_smul, ← mat_inv, ← mat_pull,
    pull_col, ← mat_smul, ← scalar_mul,
    ← det_scalar, scalar_add, scalar_one]
  rfl

theorem detP_update (h : A.PosDef) (x : QCol ι) (t : ℝ) :
    (A + t • x.cov).detP = A.detP * max (1 + t * A⁻¹.quad x) 0 := by
  rcases le_or_gt (1 + t * A⁻¹.quad x) 0 with h' | h'
  · rw [max_eq_right h', mul_zero, detP_eq_zero, posDef_update_iff h]
    exact not_lt.mpr h'
  · rw [max_eq_left h'.le, ((posDef_update_iff h).mpr h').detP_eq, h.detP_eq,
      det_update h.isUnit, abs_of_pos h']

omit [Finite κ] in
theorem det_schur_update {x : QCol ι} {t : ℝ}
    (ha : A.PosDef) (hp : (A + t • x.cov).PosDef)
    (B : QMat ι κ) (C : HMat κ) (y : QCol κ) :
    (A + t • x.cov).det •
      (A + t • x.cov).schur (B + t • (x * y.adj)) (C + t • y.cov) =
    A.det • A.schur B C +
      t • A.det • (A⁻¹.quad x • A.schur B C + (y - B.adj * A⁻¹.mat * x).cov) := by
  have h := (posDef_update_iff ha).mp hp
  rw [det_update ha.isUnit, abs_of_pos h, schur_update ha.isUnit h.ne',
    mul_smul, smul_add (1 + _), smul_smul (1 + _), mul_div_cancel₀ _ h.ne']
  module

end HMat

namespace QMat

omit [Finite ι] in
theorem vol_col (x : QCol ι) : x.vol = ‖x‖ ^ 2 := by
  rw [vol, ← HMat.scalar_tr x.sq, HMat.det_scalar]
  simp

@[simp] theorem gdet_scalar (q : ℍ) : (scalar q).gdet = ‖q‖ := by
  apply (sq_eq_sq₀ (gdet_nonneg _) (norm_nonneg _)).mp
  rw [← vol_eq, vol_col, norm_scalar]

end QMat

end OAI.NumberTheory.BSD.RADCOM

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

variable {ι κ : Type}

namespace HMat

open scoped Classical in
/-- Index a matrix by a leading singleton and its complement. -/
def firstEquiv (i : ι) : Unit ⊕ {j // j ≠ i} ≃ ι where
  toFun := Sum.elim (fun _ => i) Subtype.val
  invFun j := if h : j = i then .inl () else .inr ⟨j,h⟩
  left_inv := by
    rintro (_|j)
    · simp
    · simp [j.property]
  right_inv := by intro j; by_cases h : j = i <;> simp [h]

@[simp] theorem firstEquiv_inl (i : ι) (u : Unit) : firstEquiv i (.inl u) = i := rfl

@[simp] theorem firstEquiv_inr (i : ι) (j) : firstEquiv i (.inr j) = j := rfl

theorem card_ne [Finite ι] (i : ι) : Nat.card {j // j ≠ i} + 1 = Nat.card ι := by
  simpa [Nat.card_sum, add_comm] using Nat.card_congr (firstEquiv i)

end HMat

namespace QMat

theorem adj_select_mul_select [Finite ι] [Finite κ] {f : ι → κ}
    (hf : Function.Bijective f) :
    (select f).adj * select f = 1 := by
  let := Fintype.ofFinite κ
  rw [adj_mul_select (t := Finset.univ) hf.injective
    (by rw [Finset.coe_univ, hf.surjective.range_eq])]
  simp

theorem gdet_select [Finite ι] [Finite κ] (X : QMat ι ι) (e : κ ≃ ι) :
    (select e * X * (select e).adj).gdet = X.gdet := by
  rw [gdet_mul_comm _ _ (Nat.card_congr e),
    ← mul_assoc, adj_select_mul_select e.bijective, one_mul]

theorem gdet_triangular {α : Type*} [LinearOrder α] [Fintype ι]
    (tag : ι → α) (X : QMat ι ι)
    (h : ∀ i j, i ≠ j → tag j ≤ tag i → X i j = 0) :
    X.gdet = ∏ i, ‖X i i‖ := by
  classical
  induction n : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    cases isEmpty_or_nonempty ι
    · simp [gdet_of_isEmpty]
    obtain ⟨i, hi⟩ := Finite.exists_min tag
    let e := HMat.firstEquiv i
    let Y := select e * X * (select e).adj
    have hy r c : Y r c = X (e r) (e c) := by simp [Y]
    have hy' : Y = block (scalar (X i i)) Y.top.right 0 Y.bot.right := by
      ext (u|r) (v|c) : 1
      · exact hy _ _
      · rfl
      · rw [hy]; exact h _ _ r.2 (hi r)
      · rfl
    rw [← gdet_select X e]
    change Y.gdet = _
    rw [hy', gdet_block_upper, gdet_scalar,
      ← e.prod_comp, Fintype.prod_sum_type]
    rw [ih _ ?_ (fun j => tag j.1) Y.bot.right ?_ rfl]
    · simp [hy, e]
    · have := HMat.card_ne i; omega
    · intro r c hne hle
      change Y (.inr r) (.inr c) = 0
      rw [hy]
      exact h _ _ (fun eq => hne (Subtype.ext eq)) hle

theorem gdet_diag [Fintype ι] (d : ι → ℍ) :
    (diag d).gdet = ∏ i, ‖d i‖ := by
  classical
  rw [gdet_triangular (fun _ => (0 : ℕ))]
  · simp
  · intro i j h _; simp [diag_apply, h]

end QMat

namespace HMat

theorem det_diag [Fintype ι] (d : ι → ℝ) :
    (diag d).det = ∏ i, |d i| := by
  simp [det, QMat.gdet_diag]

theorem detP_diag [Fintype ι] (d : ι → ℝ) :
    (diag d).detP = ∏ i, max (d i) 0 := by
  by_cases h : ∀ i, 0 < d i
  · rw [(posDef_diag.mpr h).detP_eq, det_diag]
    exact Finset.prod_congr rfl (fun i _ => by rw [abs_of_pos (h i), max_eq_left (h i).le])
  rw [detP_of_not_posDef (posDef_diag.not.mpr h)]
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right (not_lt.mp hi))).symm

end HMat
end OAI.NumberTheory.BSD.RADCOM
