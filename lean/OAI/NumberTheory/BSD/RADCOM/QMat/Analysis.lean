module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Frobenius geometry

The topology we use on finitary matrices is the Frobenius one.
Matrix product and trace of product are bounded bilinear maps;
trace by itself is continuous in finite dimensions (or restricted to
matrices supported on a fixed finite set of rows etc.).
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

open scoped RealInnerProductSpace

section InnerProductSpace

instance : Inner ℝ (QMat ι κ) := ⟨fun A B => (A * B.adj).tr⟩

theorem inner_def (A B : QMat ι κ) : ⟪A, B⟫ = (A * B.adj).tr := rfl

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem inner_eq_sum (hs : A.Rows s) (ht : A.Cols t) (B : QMat ι κ) :
    ⟪A, B⟫ = ∑ i ∈ s, ∑ j ∈ t, ⟪A i j, B i j⟫ := by
  rw [inner_def, tr_of_rows (hs.mul _)]
  simp only [mul_apply_of_cols ht, adj_apply, re_sum, Quaternion.inner_def]

theorem inner_self_eq_sum (hs : A.Rows s) (ht : A.Cols t) :
    ⟪A, A⟫ = ∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2 := by
  rw [inner_eq_sum hs ht]
  simp only [real_inner_self_eq_norm_sq]

theorem inner_self_nonneg' (A : QMat ι κ) : 0 ≤ ⟪A, A⟫ := by
  obtain ⟨s, hs⟩ := A.exists_rows
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [inner_self_eq_sum hs ht]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem entry_le' (A : QMat ι κ) (i j) : ‖A i j‖ ^ 2 ≤ ⟪A, A⟫ := by
  by_cases hp : A i j = 0
  · simpa [hp] using inner_self_nonneg' A
  obtain ⟨s, hs⟩ := A.exists_rows
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [inner_self_eq_sum hs ht]
  calc
    _ ≤ ∑ j ∈ t, ‖A i j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖A i j‖ ^ 2) (fun _ _ => sq_nonneg _) (ht hp)
    _ ≤ _ := by
      exact Finset.single_le_sum (f := fun i => ∑ j ∈ t, ‖A i j‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hs hp)

/-- Frobenius geometry data. -/
@[instance_reducible] def innerCore : InnerProductSpace.Core ℝ (QMat ι κ) where
  conj_inner_symm A B := by
    change ⟪B, A⟫ = ⟪A, B⟫
    rw [inner_def, inner_def, ← tr_adj, adj_mul, adj_adj]
  add_left _ _ _ := by simp only [inner_def, add_mul, tr_add]
  smul_left _ _ _ := by simp only [inner_def, smul_mul, tr_smul]; rfl
  re_inner_nonneg := inner_self_nonneg'
  definite A h := by
    refine QMat.ext fun i j => ?_
    have hs := (entry_le' A i j).trans_eq h
    have : ‖A i j‖ ^ 2 = 0 := hs.antisymm (sq_nonneg _)
    simpa using this

instance : NormedAddCommGroup (QMat ι κ) :=
  innerCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ (QMat ι κ) :=
  .ofCore innerCore.toCore

theorem norm_sq_eq_sum (hs : A.Rows s) (ht : A.Cols t) :
    ‖A‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_eq_sum hs ht]

theorem norm_entry_le (A : QMat ι κ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  have h := entry_le' A i j
  rw [real_inner_self_eq_norm_sq] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

end InnerProductSpace

section Norm

theorem inner_eq_tr (A B : QMat ι κ) : ⟪A, B⟫ = (A.adj * B).tr := by
  rw [real_inner_comm, inner_def, tr_mul_comm]

@[simp] theorem tr_mul_self_adj (A : QMat ι κ) :
    (A * A.adj).tr = ‖A‖ ^ 2 :=
  real_inner_self_eq_norm_sq A

@[simp] theorem tr_adj_mul_self (A : QMat ι κ) :
    (A.adj * A).tr = ‖A‖ ^ 2 := by
  rw [tr_mul_comm, tr_mul_self_adj]

theorem inner_mul_left (A : QMat ι κ) (B : QMat κ γ) (C : QMat ι γ) :
    ⟪A * B, C⟫ = ⟪B, A.adj * C⟫ := by
  rw [inner_eq_tr, inner_eq_tr, adj_mul, mul_assoc]

theorem inner_mul_right (A : QMat ι κ) (B : QMat κ γ) (C : QMat ι γ) :
    ⟪A * B, C⟫ = ⟪A, C * B.adj⟫ := by
  rw [inner_def, inner_def, adj_mul, adj_adj, mul_assoc]

@[simp] theorem inner_adj_adj (A B : QMat ι κ) : ⟪A.adj, B.adj⟫ = ⟪A, B⟫ := by
  rw [inner_def, inner_eq_tr A, adj_adj]

@[simp] theorem norm_adj (A : QMat ι κ) : ‖A.adj‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_adj_adj, real_inner_self_eq_norm_sq]

@[simp] theorem adj_mul_self_eq_zero (A : QMat ι κ) :
    A.adj * A = 0 ↔ A = 0 := by
  constructor
  · intro h
    simpa using congrArg tr h
  · rintro rfl; simp

@[simp] theorem mul_self_adj_eq_zero (A : QMat ι κ) :
    A * A.adj = 0 ↔ A = 0 := by
  constructor
  · intro h
    simpa using congrArg tr h
  · rintro rfl; simp

theorem abs_tr_mul_le (A : QMat ι κ) (B : QMat κ ι) :
    |(A * B).tr| ≤ ‖A‖ * ‖B‖ := by
  simpa only [inner_def, adj_adj, norm_adj] using abs_real_inner_le_norm A B.adj

@[simp] theorem norm_single (i : ι) (j : κ) (q : ℍ) : ‖single i j q‖ = ‖q‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_sum (rows_single (Finset.mem_singleton_self i) _ _)
    (cols_single _ (Finset.mem_singleton_self j) _)]
  simp [single_apply]

@[simp] theorem norm_unitRow (i : ι) : ‖unitRow i‖ = 1 := by simp [unitRow]

@[simp] theorem norm_unitCol (i : ι) : ‖unitCol i‖ = 1 := by simp [unitCol]

@[simp] theorem norm_scalar (q : ℍ) : ‖scalar q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_sum (rows_univ _) (cols_univ _)]
  simp

theorem norm_sq_diagId (s : Finset ι) : ‖diagId s‖ ^ 2 = s.card := by
  rw [← tr_adj_mul_self, adj_diagId, diagId_self, tr_diagId]

theorem norm_diagId (s : Finset ι) : ‖diagId s‖ = Real.sqrt s.card := by
  rw [← norm_sq_diagId, Real.sqrt_sq (norm_nonneg _)]

theorem norm_sq_one [Finite ι] : ‖(1 : QMat ι ι)‖ ^ 2 = Nat.card ι := by
  rw [← tr_adj_mul_self, adj_one, one_mul, tr_one]

theorem norm_one [Finite ι] : ‖(1 : QMat ι ι)‖ = Real.sqrt (Nat.card ι) := by
  rw [← norm_sq_one, Real.sqrt_sq (norm_nonneg _)]

theorem Rows.abs_tr_le {A : QMat ι ι} {s} (h : A.Rows s) :
    |A.tr| ≤ Real.sqrt s.card * ‖A‖ := by
  simpa only [h.diagId_mul, norm_diagId] using abs_tr_mul_le (diagId s) A

theorem Cols.abs_tr_le {A : QMat ι ι} {s} (h : A.Cols s) :
    |A.tr| ≤ Real.sqrt s.card * ‖A‖ := by
  simpa using h.adj.abs_tr_le

theorem abs_tr_le [Finite ι] (A : QMat ι ι) :
    |A.tr| ≤ Real.sqrt (Nat.card ι) * ‖A‖ := by
  simpa only [one_mul, norm_one] using abs_tr_mul_le (1 : QMat ι ι) A

theorem hermitian_unit {A : QMat Unit Unit} (h : A.adj = A) :
    A = A.tr • 1 := by
  have h₂ := self_add_adj_unit A
  rw [h, two_mul, add_smul] at h₂
  have he : (2 : ℝ) • A = (2 : ℝ) • A.tr • (1 : QMat Unit Unit) := by
    simpa only [two_smul] using h₂
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) he

theorem row_mul_adj (v : QRow ι) : v * v.adj = ‖v‖ ^ 2 • 1 := by
  rw [← tr_mul_self_adj]
  exact hermitian_unit (by simp)

theorem adj_mul_col (v : QCol ι) : v.adj * v = ‖v‖ ^ 2 • 1 := by
  rw [← tr_adj_mul_self]
  exact hermitian_unit (by simp)

theorem norm_col_mul_row (v : QCol ι) (w : QRow κ) :
    ‖v * w‖ = ‖v‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← tr_adj_mul_self, adj_mul, mul_assoc, ← mul_assoc v.adj, adj_mul_col,
    smul_mul, one_mul, mul_smul, tr_smul, tr_adj_mul_self, mul_pow]

@[simp] theorem norm_scalar_mul (q : ℍ) (v : QRow ι) :
    ‖scalar q * v‖ = ‖q‖ * ‖v‖ := by rw [norm_col_mul_row, norm_scalar]

@[simp] theorem norm_mul_scalar (v : QCol ι) (q : ℍ) :
    ‖v * scalar q‖ = ‖v‖ * ‖q‖ := by rw [norm_col_mul_row, norm_scalar]

theorem norm_sq_eq_sum_row {A : QMat ι κ} {s} (h : A.Rows s) :
    ‖A‖ ^ 2 = ∑ i ∈ s, ‖unitRow i * A‖ ^ 2 := by
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [norm_sq_eq_sum h ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_eq_sum (rows_univ _) (ht.mul _)]
  simp only [unitRow_mul_apply, Fintype.sum_unique]

theorem norm_sq_eq_sum_col {A : QMat ι κ} {t} (h : A.Cols t) :
    ‖A‖ ^ 2 = ∑ j ∈ t, ‖A * unitCol j‖ ^ 2 := by
  rw [← norm_adj A, norm_sq_eq_sum_row h.adj]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← norm_adj (_ * _), adj_mul, adj_adj, adj_unitRow]

private theorem norm_row_mul_le (v : QRow ι) (B : QMat ι κ) :
    ‖v * B‖ ≤ ‖v‖ * ‖B‖ := by
  rcases (norm_nonneg (v * B)).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  calc
    ‖v * B‖ * ‖v * B‖ = ⟪v * B, v * B⟫ := by rw [real_inner_self_eq_norm_sq, sq]
    _ = ⟪B, v.adj * (v * B)⟫ := inner_mul_left ..
    _ ≤ _ := by
      apply (le_abs_self _).trans
      apply (abs_real_inner_le_norm _ _).trans_eq
      rw [norm_col_mul_row, norm_adj]
      ring

theorem norm_mul_le (A : QMat ι κ) (B : QMat κ γ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  obtain ⟨s, h⟩ := A.exists_rows
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, norm_sq_eq_sum_row (h.mul _), norm_sq_eq_sum_row h, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_row_mul_le _ _) _

instance : NonUnitalNormedRing (QMat ι ι) where
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul_le := norm_mul_le

instance [Finite ι] : NormedRing (QMat ι ι) where
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul_le := norm_mul_le

instance [Finite ι] : NormedAlgebra ℝ (QMat ι ι) where
  norm_smul_le := norm_smul_le

instance : NormedStarGroup (QMat ι ι) where
  norm_star_le A := (norm_adj A).le

end Norm

section Continuity

/-- Matrix multiplication is a bounded bilinear map. -/
def mulL : QMat ι κ →L[ℝ] QMat κ γ →L[ℝ] QMat ι γ :=
  mulLinear.mkContinuous₂ 1 fun A B => by
    rw [_root_.one_mul]; exact norm_mul_le A B

@[simp] theorem mulL_apply (A : QMat ι κ) (B : QMat κ γ) :
    mulL A B = A * B := rfl

/-- Entry as continuous linear map. -/
def entryL (i : ι) (j : κ) : QMat ι κ →L[ℝ] ℍ :=
  (entry i j).mkContinuous 1 fun A => by
    rw [_root_.one_mul]; exact norm_entry_le A i j

@[simp] theorem entryL_apply (i : ι) (j : κ) (A : QMat ι κ) :
    entryL i j A = A i j := rfl

/-- Trace on a finite-dimensional block. -/
def trL [Finite ι] : QMat ι ι →L[ℝ] ℝ :=
  trLinear.mkContinuous _ abs_tr_le

@[simp] theorem trL_apply [Finite ι] (A : QMat ι ι) :
    trL A = A.tr := rfl

/-- Adjoint as linear isometry. -/
def adjₗᵢ : QMat ι κ ≃ₗᵢ[ℝ] QMat κ ι :=
  ⟨adjLinearEquiv, norm_adj⟩

@[simp] theorem adjₗᵢ_apply (A : QMat ι κ) : adjₗᵢ A = A.adj := rfl

@[simp] theorem adjₗᵢ_symm :
    (adjₗᵢ : QMat ι κ ≃ₗᵢ[ℝ] QMat κ ι).symm = adjₗᵢ := rfl

/-- Scalars as a linear isometry onto one-by-one matrices. -/
def scalarₗᵢ : ℍ ≃ₗᵢ[ℝ] QMat Unit Unit where
  toFun := scalar
  invFun A := A () ()
  left_inv _ := rfl
  right_inv := scalar_entry_self
  map_add' := scalar_add
  map_smul' := scalar_smul
  norm_map' := norm_scalar

@[simp] theorem scalarₗᵢ_apply (q : ℍ) : scalarₗᵢ q = scalar q := rfl

@[simp] theorem scalarₗᵢ_symm_apply (A : QMat Unit Unit) :
    scalarₗᵢ.symm A = A () () := rfl

theorem continuous_mul :
    Continuous (fun p : QMat ι κ × QMat κ γ => p.1 * p.2) :=
  mulL.continuous₂

@[fun_prop] theorem continuous_entry (i : ι) (j : κ) :
    Continuous (fun A : QMat ι κ => A i j) :=
  (entryL i j).continuous

@[fun_prop] theorem continuous_adj : Continuous (fun A : QMat ι κ => A.adj) :=
  adjₗᵢ.continuous

@[fun_prop] theorem continuous_tr [Finite ι] : Continuous (fun A : QMat ι ι => A.tr) :=
  trL.continuous

@[fun_prop] theorem continuous_scalar : Continuous scalar :=
  scalarₗᵢ.continuous

theorem continuous_tr_mul :
    Continuous (fun p : QMat ι κ × QMat κ ι => (p.1 * p.2).tr) := by
  have h : Continuous (fun p : QMat ι κ × QMat κ ι => ⟪p.1, p.2.adj⟫) :=
    continuous_fst.inner (continuous_adj.comp continuous_snd)
  simpa only [inner_def, adj_adj] using h

open scoped Topology

section
variable {X : Type*} {l : Filter X}

theorem _root_.Filter.Tendsto.qmat_entry {f : X → QMat ι κ} {f₀ : QMat ι κ}
    (hf : Filter.Tendsto f l (𝓝 f₀)) (i : ι) (j : κ) :
    Filter.Tendsto (fun x => f x i j) l (𝓝 (f₀ i j)) :=
  ((continuous_entry i j).continuousAt.tendsto.comp hf :)

theorem _root_.Filter.Tendsto.qmat_adj {f : X → QMat ι κ} {f₀ : QMat ι κ}
    (hf : Filter.Tendsto f l (𝓝 f₀)) :
    Filter.Tendsto (fun x => (f x).adj) l (𝓝 ((f₀).adj)) :=
  (continuous_adj.continuousAt.tendsto.comp hf :)

theorem _root_.Filter.Tendsto.qmat_mul {f : X → QMat ι κ} {f₀ : QMat ι κ} {g : X → QMat κ γ} {g₀ : QMat κ γ}
    (hf : Filter.Tendsto f l (𝓝 f₀)) (hg : Filter.Tendsto g l (𝓝 g₀)) :
    Filter.Tendsto (fun x => f x * g x) l (𝓝 (f₀ * g₀)) :=
  (continuous_mul.continuousAt.tendsto.comp (hf.prodMk_nhds hg) :)

theorem _root_.Filter.Tendsto.qmat_tr [Finite ι] {f : X → QMat ι ι} {f₀ : QMat ι ι}
    (hf : Filter.Tendsto f l (𝓝 f₀)) :
    Filter.Tendsto (fun x => (f x).tr) l (𝓝 ((f₀).tr)) :=
  (continuous_tr.continuousAt.tendsto.comp hf :)

theorem _root_.Filter.Tendsto.qmat_tr_mul {f : X → QMat ι κ} {f₀ : QMat ι κ} {g : X → QMat κ ι} {g₀ : QMat κ ι}
    (hf : Filter.Tendsto f l (𝓝 f₀)) (hg : Filter.Tendsto g l (𝓝 g₀)) :
    Filter.Tendsto (fun x => (f x * g x).tr) l (𝓝 ((f₀ * g₀).tr)) :=
  (continuous_tr_mul.continuousAt.tendsto.comp (hf.prodMk_nhds hg) :)

end

section
variable {X : Type*} [TopologicalSpace X]

theorem _root_.Continuous.qmat_entry {f : X → QMat ι κ}
    (hf : Continuous f) (i : ι) (j : κ) :
    Continuous (fun x => f x i j) :=
  ((continuous_entry i j).comp hf :)

theorem _root_.Continuous.qmat_adj {f : X → QMat ι κ}
    (hf : Continuous f) :
    Continuous (fun x => (f x).adj) :=
  (continuous_adj.comp hf :)

@[fun_prop]
theorem _root_.Continuous.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) :=
  (continuous_mul.comp (hf.prodMk hg) :)

theorem _root_.Continuous.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : Continuous f) :
    Continuous (fun x => (f x).tr) :=
  (continuous_tr.comp hf :)

theorem _root_.Continuous.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x * g x).tr) :=
  (continuous_tr_mul.comp (hf.prodMk hg) :)

end

section
variable {X : Type*} [TopologicalSpace X] {x₀ : X}

@[fun_prop]
theorem _root_.ContinuousAt.qmat_entry {f : X → QMat ι κ}
    (hf : ContinuousAt f x₀) (i : ι) (j : κ) :
    ContinuousAt (fun x => f x i j) x₀ :=
  ((continuous_entry i j).continuousAt.comp hf :)

@[fun_prop]
theorem _root_.ContinuousAt.qmat_adj {f : X → QMat ι κ}
    (hf : ContinuousAt f x₀) :
    ContinuousAt (fun x => (f x).adj) x₀ :=
  (continuous_adj.continuousAt.comp hf :)

@[fun_prop]
theorem _root_.ContinuousAt.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x => f x * g x) x₀ :=
  (continuous_mul.continuousAt.comp (hf.prodMk hg) :)

@[fun_prop]
theorem _root_.ContinuousAt.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : ContinuousAt f x₀) :
    ContinuousAt (fun x => (f x).tr) x₀ :=
  (continuous_tr.continuousAt.comp hf :)

theorem _root_.ContinuousAt.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x => (f x * g x).tr) x₀ :=
  (continuous_tr_mul.continuousAt.comp (hf.prodMk hg) :)

end

section
variable {X : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X}

@[fun_prop]
theorem _root_.ContinuousWithinAt.qmat_entry {f : X → QMat ι κ}
    (hf : ContinuousWithinAt f s x₀) (i : ι) (j : κ) :
    ContinuousWithinAt (fun x => f x i j) s x₀ :=
  ((continuous_entry i j).continuousAt.comp_continuousWithinAt hf :)

@[fun_prop]
theorem _root_.ContinuousWithinAt.qmat_adj {f : X → QMat ι κ}
    (hf : ContinuousWithinAt f s x₀) :
    ContinuousWithinAt (fun x => (f x).adj) s x₀ :=
  (continuous_adj.continuousAt.comp_continuousWithinAt hf :)

@[fun_prop]
theorem _root_.ContinuousWithinAt.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : ContinuousWithinAt f s x₀) (hg : ContinuousWithinAt g s x₀) :
    ContinuousWithinAt (fun x => f x * g x) s x₀ :=
  (continuous_mul.continuousAt.comp_continuousWithinAt (hf.prodMk hg) :)

@[fun_prop]
theorem _root_.ContinuousWithinAt.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : ContinuousWithinAt f s x₀) :
    ContinuousWithinAt (fun x => (f x).tr) s x₀ :=
  (continuous_tr.continuousAt.comp_continuousWithinAt hf :)

theorem _root_.ContinuousWithinAt.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : ContinuousWithinAt f s x₀) (hg : ContinuousWithinAt g s x₀) :
    ContinuousWithinAt (fun x => (f x * g x).tr) s x₀ :=
  (continuous_tr_mul.continuousAt.comp_continuousWithinAt (hf.prodMk hg) :)

end

section
variable {X : Type*} [TopologicalSpace X] {s : Set X}

@[fun_prop]
theorem _root_.ContinuousOn.qmat_entry {f : X → QMat ι κ}
    (hf : ContinuousOn f s) (i : ι) (j : κ) :
    ContinuousOn (fun x => f x i j) s :=
  ((continuous_entry i j).comp_continuousOn hf :)

@[fun_prop]
theorem _root_.ContinuousOn.qmat_adj {f : X → QMat ι κ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun x => (f x).adj) s :=
  (continuous_adj.comp_continuousOn hf :)

@[fun_prop]
theorem _root_.ContinuousOn.qmat_mul {f : X → QMat ι κ} {g : X → QMat κ γ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x * g x) s :=
  (continuous_mul.comp_continuousOn (hf.prodMk hg) :)

@[fun_prop]
theorem _root_.ContinuousOn.qmat_tr [Finite ι] {f : X → QMat ι ι}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun x => (f x).tr) s :=
  (continuous_tr.comp_continuousOn hf :)

theorem _root_.ContinuousOn.qmat_tr_mul {f : X → QMat ι κ} {g : X → QMat κ ι}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (f x * g x).tr) s :=
  (continuous_tr_mul.comp_continuousOn (hf.prodMk hg) :)

end

@[fun_prop] theorem continuous_single (i : ι) (j : κ) :
    Continuous (single i j) := by
  simp_rw [show single i j = _ from funext (single_eq i j)]
  fun_prop

theorem isClosed_rows (s : Finset ι) : IsClosed {A : QMat ι κ | A.Rows s} := by
  simp_rw [← diagId_mul_eq_self]
  exact isClosed_eq (continuous_const.qmat_mul continuous_id) continuous_id

theorem isClosed_cols (t : Finset κ) : IsClosed {A : QMat ι κ | A.Cols t} := by
  simp_rw [← mul_diagId_eq_self]
  exact isClosed_eq (continuous_id.qmat_mul continuous_const) continuous_id

theorem isClosed_on (s : Finset ι) : IsClosed {A : QMat ι ι | A.On s} :=
  (isClosed_rows s).inter (isClosed_cols s)

theorem continuousOn_tr_rows (s : Finset ι) :
    ContinuousOn tr {A : QMat ι ι | A.Rows s} := by
  have h := (continuous_const (y := diagId s)).qmat_tr_mul continuous_id
  refine h.continuousOn.congr ?_
  intro A hA
  simp only [id_eq, Rows.diagId_mul hA]

theorem continuousOn_tr_cols (s : Finset ι) :
    ContinuousOn tr {A : QMat ι ι | A.Cols s} := by
  have h := continuous_id.qmat_tr_mul (continuous_const (y := diagId s))
  refine h.continuousOn.congr ?_
  intro A hA
  simp only [id_eq, Cols.mul_diagId hA]

theorem continuousOn_tr_on (s : Finset ι) :
    ContinuousOn tr {A : QMat ι ι | A.On s} :=
  (continuousOn_tr_rows s).mono fun _ h => h.1

end Continuity

section Finite

variable [Finite ι] [Finite κ]

instance : ProperSpace (QMat ι κ) := FiniteDimensional.proper ℝ _

end Finite

section Supported

theorem norm_adj_pick_mul (s : Finset ι) (A : QMat (↑s) κ) :
    ‖(pick s).adj * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← tr_adj_mul_self, adj_mul, adj_adj, mul_assoc, ← mul_assoc (pick s),
    pick_mul_adj, one_mul, tr_adj_mul_self]

theorem norm_mul_pick (t : Finset κ) (A : QMat ι (↑t)) :
    ‖A * pick t‖ = ‖A‖ := by
  rw [← norm_adj, adj_mul, norm_adj_pick_mul, norm_adj]

/-- Finite-dimensional coordinate subspace. -/
def supported (s : Finset ι) (t : Finset κ) : Submodule ℝ (QMat ι κ) where
  carrier := {A | A.Rows s ∧ A.Cols t}
  zero_mem' := ⟨rows_zero _, cols_zero _⟩
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  smul_mem' _ _ h := ⟨h.1.smul _, h.2.smul _⟩

@[simp] theorem mem_supported {A : QMat ι κ} {s t} :
    A ∈ supported s t ↔ A.Rows s ∧ A.Cols t := Iff.rfl

variable (s : Finset ι) (t : Finset κ)

/-- Extending by zero identifies the finite rectangular matrix space
with the corresponding coordinate subspace. -/
def supportedEquiv : QMat (↑s) (↑t) ≃ₗᵢ[ℝ] supported s t where
  toFun A := ⟨(pick s).adj * A * pick t,
    ((cols_pick s).adj.mul _).mul _, (cols_pick t).mul _⟩
  invFun A := pick s * A.val * (pick t).adj
  left_inv A := by
    change pick s * ((pick s).adj * A * pick t) * (pick t).adj = A
    rw [← mul_assoc (pick s), ← mul_assoc (pick s), pick_mul_adj, one_mul,
      mul_assoc, pick_mul_adj, mul_one]
  right_inv A := by
    apply Subtype.ext
    change (pick s).adj * (pick s * A.val * (pick t).adj) * pick t = A.val
    obtain ⟨h, k⟩ := mem_supported.mp A.prop
    rw [← mul_assoc (pick s).adj, ← mul_assoc (pick s).adj, adj_mul_pick, h.diagId_mul,
      mul_assoc, adj_mul_pick, k.mul_diagId]
  map_add' A B := by
    apply Subtype.ext
    change (pick s).adj * (A+B) * pick t = (pick s).adj * A * pick t + (pick s).adj * B * pick t
    rw [mul_add, add_mul]
  map_smul' r A := by
    apply Subtype.ext
    change (pick s).adj * (r • A) * pick t = r • ((pick s).adj * A * pick t)
    rw [mul_smul, smul_mul]
  norm_map' A := by
    change ‖(pick s).adj * A * pick t‖ = ‖A‖
    rw [norm_mul_pick, norm_adj_pick_mul]

@[simp] theorem supportedEquiv_apply_val (A : QMat (↑s) (↑t)) :
    (supportedEquiv s t A).val = (pick s).adj * A * pick t := rfl

@[simp] theorem supportedEquiv_symm_apply (A : supported s t) :
    (supportedEquiv s t).symm A = pick s * A.val * (pick t).adj := rfl

instance : FiniteDimensional ℝ (supported s t) :=
  (supportedEquiv s t).toLinearEquiv.finiteDimensional

theorem finrank_supported :
    Module.finrank ℝ (supported s t) = 4 * s.card * t.card := by
  rw [← (supportedEquiv s t).toLinearEquiv.finrank_eq, finrank]
  simp

end Supported

end OAI.NumberTheory.BSD.RADCOM.QMat
