module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist

/-!
A strict additive line representative of each integral symmetric matrix,
natural for reindexing and block sums. We sum off-diagonal Poincaré lines,
once per pair; a priori the sum chooses an order. Independence of choices
for symmetric matrices uses the strict (not merely Picard) symmetry of P.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable [Fintype I] [Fintype J] [Fintype K]

open scoped Matrix

def upperCoeff (T : Matrix I I ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j => if Fintype.equivFin I i < Fintype.equivFin I j then T i j else 0

private lemma upperCoeff_add (T S : Matrix I I ℤ) :
    upperCoeff (T+S) = upperCoeff T + upperCoeff S := by
  ext i j; simp [upperCoeff]; split <;> simp

private lemma upperCoeff_diag (T : Matrix I I ℤ) (i : I) :
    upperCoeff T i i = 0 := by simp [upperCoeff]

private lemma upperCoeff_sum (T : Matrix I I ℤ) (h : T.IsSymm) (i j : I) (hij : i ≠ j) :
    upperCoeff T i j + upperCoeff T j i = T i j := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne hij) with hlt | hlt
  · simp [upperCoeff, hlt, hlt.not_gt]
  · simpa [upperCoeff, hlt, hlt.not_gt] using h.apply i j

lemma double_sum_congr {A : Type*} [AddCommGroup A] (f g : I → I → A)
    (hd : ∀ i, f i i = g i i)
    (ho : ∀ i j, i ≠ j → f i j + f j i = g i j + g j i) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, g i j := by
  let e := Fintype.equivFin I
  let w (i j : I) := if e i < e j then f i j - g i j else 0
  have h (i j : I) : f i j - g i j = w i j - w j i := by
    rcases eq_or_ne i j with rfl | hn
    · rw [hd, sub_self, sub_self]
    rcases lt_or_gt_of_ne (e.injective.ne hn) with hlt | hlt
    · simp [w, hlt, hlt.not_gt]
    · simpa [w, hlt, hlt.not_gt, sub_eq_sub_iff_add_eq_add, add_comm] using ho i j hn
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

def thetaMat (T : Matrix I I ℤ) : Line (mp I) :=
  (∑ i, T i i • theta.pull (axis i)) +
    ∑ i, ∑ j, upperCoeff T i j • P (axis i) (axis j)

lemma thetaMat_add (T S : Matrix I I ℤ) :
    thetaMat (T+S) = thetaMat T + thetaMat S := by
  simp only [thetaMat, upperCoeff_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm ..

def thetaMatHom (I : Type) [Fintype I] : Matrix I I ℤ →+ Line (mp I) :=
  .mk' thetaMat thetaMat_add

@[simp] lemma thetaMat_zero : thetaMat (0 : Matrix I I ℤ) = 0 := map_zero (thetaMatHom I)
lemma thetaMat_neg (T : Matrix I I ℤ) : thetaMat (-T) = -thetaMat T :=
  map_neg (thetaMatHom I) T
lemma thetaMat_sub (T S : Matrix I I ℤ) :
    thetaMat (T-S) = thetaMat T - thetaMat S := map_sub (thetaMatHom I) T S
lemma thetaMat_nsmul (n : ℕ) (T : Matrix I I ℤ) :
    thetaMat (n • T) = n • thetaMat T := map_nsmul (thetaMatHom I) n T
lemma thetaMat_zsmul (n : ℤ) (T : Matrix I I ℤ) :
    thetaMat (n • T) = n • thetaMat T := map_zsmul (thetaMatHom I) n T
lemma thetaMat_sum {ι : Type*} (s : Finset ι) (T : ι → Matrix I I ℤ) :
    thetaMat (∑ i ∈ s, T i) = ∑ i ∈ s, thetaMat (T i) := map_sum (thetaMatHom I) T s

lemma matrix_expand [DecidableEq I] (T : Matrix I I ℤ) (h : T.IsSymm) :
    (∑ i, T i i • Matrix.single i i (1 : ℤ)) +
      (∑ i, ∑ j, upperCoeff T i j •
        (Matrix.single i j (1 : ℤ) + Matrix.single j i 1)) = T := by
  simp_rw [smul_add, Finset.sum_add_distrib, Matrix.smul_single, smul_eq_mul, mul_one]
  ext i j
  simp [Matrix.sum_apply, Matrix.single, ite_and, Finset.sum_ite_irrel]
  rcases eq_or_ne i j with rfl | hn
  · simp [upperCoeff_diag]
  · simp [hn, upperCoeff_sum T h i j hn]

lemma isMat_thetaMat {T : Matrix I I ℤ} (h : T.IsSymm) : IsMat (thetaMat T) T := by
  classical
  conv_rhs => rw [← matrix_expand T h]
  unfold thetaMat
  exact .add (.sum fun i _ => (isMat_axis i).zsmul _) (.sum fun i _ =>
    .sum fun j _ => (isMat_P_axis i j).zsmul _)

lemma thetaMat_diagonal [DecidableEq I] (d : I → ℤ) :
    thetaMat (Matrix.diagonal d) = ∑ i, d i • theta.pull (axis i) := by
  have h : upperCoeff (Matrix.diagonal d) = 0 := by
    ext i j
    rcases eq_or_ne i j with rfl | hn
    · exact upperCoeff_diag ..
    · simp [upperCoeff, hn]
  simp [thetaMat, h]

lemma thetaMat_one [DecidableEq I] :
    thetaMat (1 : Matrix I I ℤ) = ∑ i, theta.pull (axis i) := by
  simpa using thetaMat_diagonal (1 : I → ℤ)

/-- Contribution of a principal submatrix. -/
lemma pull_thetaMat_submatrix {T : Matrix J J ℤ} {S : Matrix I I ℤ} (h : T.IsSymm)
    (f : I → J) (hf : Function.Injective f) (he : T.submatrix f f = S) :
    (thetaMat S).pull (rename f) =
      (∑ i, T (f i) (f i) • theta.pull (axis (f i))) +
      ∑ i, ∑ j, upperCoeff T (f i) (f j) • P (axis (f i)) (axis (f j)) := by
  rw [← he]
  simp only [thetaMat, Line.pull_add, line_pull_sum, Line.pull_zsmul,
    ← Line.pull_comp, pull_P, rename_axis, Matrix.submatrix_apply, add_right_inj]
  apply double_sum_congr
  · simp [upperCoeff_diag]
  intro i j hn
  rw [P_comm (axis (f j)), ← add_smul, ← add_smul,
    upperCoeff_sum _ (h.submatrix _) i j hn, upperCoeff_sum T h _ _ (hf.ne hn)]
  rfl

lemma thetaMat_reindex {T : Matrix J J ℤ} {T₁ : Matrix I I ℤ} (h : T.IsSymm)
    (e : I ≃ J) (he : T.submatrix e e = T₁) :
    thetaMat T = (thetaMat T₁).pull (rename e) := by
  rw [pull_thetaMat_submatrix h e e.injective he, thetaMat]
  simp_rw [← e.sum_comp]

lemma thetaMat_blocks {T : Matrix K K ℤ} {T₁ : Matrix I I ℤ} {T₂ : Matrix J J ℤ}
    (h : T.IsSymm) (e : I ⊕ J ≃ K)
    (he : T.submatrix e e = Matrix.fromBlocks T₁ 0 0 T₂) :
    thetaMat T = (thetaMat T₁).pull (rename (e ∘ Sum.inl)) +
      (thetaMat T₂).pull (rename (e ∘ Sum.inr)) := by
  have H (i j) : T (e i) (e j) = _ := congrFun (congrFun he i) j
  have hl (i j) : upperCoeff T (e (.inl i)) (e (.inr j)) = 0 := by simp [upperCoeff, H]
  have hr (i j) : upperCoeff T (e (.inr i)) (e (.inl j)) = 0 := by simp [upperCoeff, H]
  rw [pull_thetaMat_submatrix (S := T₁) h _ (e.injective.comp Sum.inl_injective)
      (Matrix.ext fun i j => H (.inl i) (.inl j)),
    pull_thetaMat_submatrix (S := T₂) h _ (e.injective.comp Sum.inr_injective)
      (Matrix.ext fun i j => H (.inr i) (.inr j)), thetaMat]
  simp [← e.sum_comp, Fintype.sum_sum_type, hl, hr]
  exact add_add_add_comm ..

/-- Adjustment by restriction to a path. -/
def adj (a : I → Γ) (w : I → ℤ) (T : Matrix I I ℤ) : Line M :=
  (thetaMat T).pull (path a w)

lemma isTwist_adj {T : Matrix I I ℤ} (h : T.IsSymm) (a : I → Γ) (w : I → ℤ) :
    IsTwist (adj a w T) (qval T w) := (isMat_thetaMat h).pull_path a w

@[simp] lemma adj_zero (a : I → Γ) (w : I → ℤ) : adj a w 0 = 0 := by simp [adj]

lemma adj_add (a : I → Γ) (w : I → ℤ) (T S : Matrix I I ℤ) :
    adj a w (T+S) = adj a w T + adj a w S := by simp [adj, thetaMat_add]

lemma adj_path_zero {T : Matrix I I ℤ} (h : T.IsSymm) (a : I → Γ) :
    adj a 0 T = 0 := by
  rw [adj, path_zero]
  exact (isMat_thetaMat h).pull_tors _

lemma pull_adj_stepM (a : I → Γ) (w : I → ℤ) (T : Matrix I I ℤ)
    (b : Γ) (n : ℤ) :
    (adj a w T).pull (stepM b n) = adj (pathT a w b) (n • w) T := by
  rw [adj, adj, ← Line.pull_comp, stepM_path]

lemma adj_reindex {T : Matrix J J ℤ} {T₁ : Matrix I I ℤ} (h : T.IsSymm)
    (e : I ≃ J) (he : T.submatrix e e = T₁) (a : J → Γ) (w : J → ℤ) :
    adj a w T = adj (a ∘ e) (w ∘ e) T₁ := by
  rw [adj, thetaMat_reindex h e he, ← Line.pull_comp, path_rename, adj]

lemma adj_blocks {T : Matrix K K ℤ} {T₁ : Matrix I I ℤ} {T₂ : Matrix J J ℤ}
    (h : T.IsSymm) (e : I ⊕ J ≃ K)
    (he : T.submatrix e e = Matrix.fromBlocks T₁ 0 0 T₂)
    (a : K → Γ) (w : K → ℤ) :
    adj a w T = adj (a ∘ e ∘ Sum.inl) (w ∘ e ∘ Sum.inl) T₁ +
      adj (a ∘ e ∘ Sum.inr) (w ∘ e ∘ Sum.inr) T₂ := by
  rw [adj, thetaMat_blocks h e he, Line.pull_add, ← Line.pull_comp, ← Line.pull_comp,
    path_rename, path_rename, adj, adj]

end OAI.NumberTheory.BSD.RADCOM.C11EC
