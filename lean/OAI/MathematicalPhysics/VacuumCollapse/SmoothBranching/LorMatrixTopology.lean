module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Continuity for matrix operations

`Tendsto`, `ContinuousAt`, ... counterparts of Mathlib's `Continuous.matrix_mul` etc.
Also elementary componentwise norm estimates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter Set Matrix
open scoped Topology

variable {X : Type*} {l : Filter X}

-- Helpers avoiding expensive definitional equality involving Function.comp.

lemma tendsto_app {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E → F) (hf : Continuous f) {a : X → E} {a₀ : E}
    (ha : Tendsto a l (𝓝 a₀)) : Tendsto (fun x => f (a x)) l (𝓝 (f a₀)) :=
  (hf.tendsto _).comp ha

lemma tendsto_app₂ {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (f : E → F → G) (hf : Continuous (fun p : E × F => f p.1 p.2))
    {a : X → E} {b : X → F} {a₀ : E} {b₀ : F}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun x => f (a x) (b x)) l (𝓝 (f a₀ b₀)) :=
  tendsto_app _ hf (ha.prodMk_nhds hb)

section RealMatrix

variable {m n k k' : Type*}
variable {A : X → Matrix m n ℝ} {A₀ : Matrix m n ℝ}
variable {B : X → Matrix n k ℝ} {B₀ : Matrix n k ℝ}
variable {C : X → Matrix n n ℝ} {C₀ : Matrix n n ℝ}
variable {u v : X → n → ℝ} {u₀ v₀ : n → ℝ}
variable {w : X → m → ℝ} {w₀ : m → ℝ}

protected lemma Extensions.Continuous.matrix_col [TopologicalSpace X]
    (hA : Continuous A) (j : n) : Continuous (fun x => (A x).col j) :=
  continuous_pi fun i => hA.matrix_elem i j

protected lemma Extensions.Filter.Tendsto.matrix_elem
    (hA : Tendsto A l (𝓝 A₀)) (i : m) (j : n) :
    Tendsto (fun x => A x i j) l (𝓝 (A₀ i j)) :=
  tendsto_app (fun A : Matrix m n ℝ => A i j) (continuous_id'.matrix_elem i j) hA

open Extensions

protected lemma Extensions.Filter.Tendsto.matrix_col
    (hA : Tendsto A l (𝓝 A₀)) (j : n) :
    Tendsto (fun x => (A x).col j) l (𝓝 (A₀.col j)) :=
  tendsto_app (fun A : Matrix m n ℝ => A.col j) (continuous_id'.matrix_col j) hA

protected lemma Extensions.Filter.Tendsto.matrix_submatrix
    (hA : Tendsto A l (𝓝 A₀)) (r : k → m) (c : k' → n) :
    Tendsto (fun x => (A x).submatrix r c) l (𝓝 (A₀.submatrix r c)) :=
  tendsto_app (fun A : Matrix m n ℝ => A.submatrix r c) (continuous_id'.matrix_submatrix r c) hA

protected lemma Extensions.Filter.Tendsto.matrix_transpose
    (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun x => (A x)ᵀ) l (𝓝 (A₀ᵀ)) :=
  tendsto_app transpose continuous_id'.matrix_transpose hA

protected lemma Extensions.Filter.Tendsto.matrix_vecMulVec
    (hw : Tendsto w l (𝓝 w₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun x => vecMulVec (w x) (v x)) l (𝓝 (vecMulVec w₀ v₀)) :=
  tendsto_app₂ vecMulVec (continuous_fst.matrix_vecMulVec continuous_snd) hw hv

protected lemma Extensions.Filter.Tendsto.matrix_mul [Fintype n]
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun x => A x * B x) l (𝓝 (A₀ * B₀)) :=
  tendsto_app₂ (· * ·) (continuous_fst.matrix_mul continuous_snd) hA hB

protected lemma Extensions.Filter.Tendsto.matrix_mulVec [Fintype n]
    (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun x => A x *ᵥ v x) l (𝓝 (A₀ *ᵥ v₀)) :=
  tendsto_app₂ (· *ᵥ ·) (continuous_fst.matrix_mulVec continuous_snd) hA hv

protected lemma Extensions.Filter.Tendsto.matrix_vecMul [Fintype m]
    (hw : Tendsto w l (𝓝 w₀)) (hA : Tendsto A l (𝓝 A₀)) :
    Tendsto (fun x => w x ᵥ* A x) l (𝓝 (w₀ ᵥ* A₀)) :=
  tendsto_app₂ (· ᵥ* ·) (continuous_fst.matrix_vecMul continuous_snd) hw hA

protected lemma Extensions.Filter.Tendsto.dotProduct [Fintype n]
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun x => u x ⬝ᵥ v x) l (𝓝 (u₀ ⬝ᵥ v₀)) :=
  tendsto_app₂ _root_.dotProduct (continuous_fst.dotProduct continuous_snd) hu hv

protected lemma Extensions.Filter.Tendsto.matrix_trace [Fintype n]
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto (fun x => (C x).trace) l (𝓝 (C₀.trace)) :=
  tendsto_app Matrix.trace continuous_id'.matrix_trace hC

protected lemma Extensions.Filter.Tendsto.matrix_det [Fintype n] [DecidableEq n]
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto (fun x => (C x).det) l (𝓝 (C₀.det)) :=
  tendsto_app det continuous_id'.matrix_det hC

lemma tendsto_matrix :
    Tendsto A l (𝓝 A₀) ↔ ∀ i j, Tendsto (fun x => A x i j) l (𝓝 (A₀ i j)) :=
  ⟨fun h => h.matrix_elem,
   fun h => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)⟩

protected lemma Extensions.Filter.Tendsto.eventually_det_ne [Fintype n] [DecidableEq n]
    (hC : Tendsto C l (𝓝 C₀)) (hd : C₀.det ≠ 0) : ∀ᶠ x in l, (C x).det ≠ 0 :=
  hC.matrix_det.eventually (isOpen_ne.mem_nhds hd)

protected lemma Extensions.Filter.Tendsto.matrix_inv [Fintype n] [DecidableEq n]
    (hC : Tendsto C l (𝓝 C₀)) (hd : C₀.det ≠ 0) :
    Tendsto (fun x => (C x)⁻¹) l (𝓝 (C₀⁻¹)) := by
  have hi : ContinuousAt Ring.inverse C₀.det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv _ hi).tendsto.comp hC

variable [TopologicalSpace X] {s : Set X} {x : X}

protected lemma Extensions.ContinuousWithinAt.matrix_elem
    (hA : ContinuousWithinAt A s x) (i : m) (j : n) :
    ContinuousWithinAt (fun x => A x i j) s x :=
  Filter.Tendsto.matrix_elem hA i j

protected lemma Extensions.ContinuousWithinAt.matrix_col
    (hA : ContinuousWithinAt A s x) (j : n) :
    ContinuousWithinAt (fun x => (A x).col j) s x :=
  Filter.Tendsto.matrix_col hA j

protected lemma Extensions.ContinuousWithinAt.matrix_submatrix
    (hA : ContinuousWithinAt A s x) (r : k → m) (c : k' → n) :
    ContinuousWithinAt (fun x => (A x).submatrix r c) s x :=
  Filter.Tendsto.matrix_submatrix hA r c

protected lemma Extensions.ContinuousWithinAt.matrix_transpose
    (hA : ContinuousWithinAt A s x) :
    ContinuousWithinAt (fun x => (A x)ᵀ) s x :=
  Filter.Tendsto.matrix_transpose hA

protected lemma Extensions.ContinuousWithinAt.matrix_vecMulVec
    (hw : ContinuousWithinAt w s x) (hv : ContinuousWithinAt v s x) :
    ContinuousWithinAt (fun x => vecMulVec (w x) (v x)) s x :=
  Filter.Tendsto.matrix_vecMulVec hw hv

protected lemma Extensions.ContinuousWithinAt.matrix_mul [Fintype n]
    (hA : ContinuousWithinAt A s x) (hB : ContinuousWithinAt B s x) :
    ContinuousWithinAt (fun x => A x * B x) s x :=
  Filter.Tendsto.matrix_mul hA hB

protected lemma Extensions.ContinuousWithinAt.matrix_mulVec [Fintype n]
    (hA : ContinuousWithinAt A s x) (hv : ContinuousWithinAt v s x) :
    ContinuousWithinAt (fun x => A x *ᵥ v x) s x :=
  Filter.Tendsto.matrix_mulVec hA hv

protected lemma Extensions.ContinuousWithinAt.matrix_vecMul [Fintype m]
    (hw : ContinuousWithinAt w s x) (hA : ContinuousWithinAt A s x) :
    ContinuousWithinAt (fun x => w x ᵥ* A x) s x :=
  Filter.Tendsto.matrix_vecMul hw hA

protected lemma Extensions.ContinuousWithinAt.dotProduct [Fintype n]
    (hu : ContinuousWithinAt u s x) (hv : ContinuousWithinAt v s x) :
    ContinuousWithinAt (fun x => u x ⬝ᵥ v x) s x :=
  Filter.Tendsto.dotProduct hu hv

protected lemma Extensions.ContinuousWithinAt.matrix_trace [Fintype n]
    (hC : ContinuousWithinAt C s x) :
    ContinuousWithinAt (fun x => (C x).trace) s x :=
  Filter.Tendsto.matrix_trace hC

protected lemma Extensions.ContinuousWithinAt.matrix_det [Fintype n] [DecidableEq n]
    (hC : ContinuousWithinAt C s x) :
    ContinuousWithinAt (fun x => (C x).det) s x :=
  Filter.Tendsto.matrix_det hC

protected lemma Extensions.ContinuousAt.matrix_elem
    (hA : ContinuousAt A x) (i : m) (j : n) :
    ContinuousAt (fun x => A x i j) x :=
  Filter.Tendsto.matrix_elem hA i j

protected lemma Extensions.ContinuousAt.matrix_col
    (hA : ContinuousAt A x) (j : n) :
    ContinuousAt (fun x => (A x).col j) x :=
  Filter.Tendsto.matrix_col hA j

protected lemma Extensions.ContinuousAt.matrix_submatrix
    (hA : ContinuousAt A x) (r : k → m) (c : k' → n) :
    ContinuousAt (fun x => (A x).submatrix r c) x :=
  Filter.Tendsto.matrix_submatrix hA r c

protected lemma Extensions.ContinuousAt.matrix_transpose
    (hA : ContinuousAt A x) :
    ContinuousAt (fun x => (A x)ᵀ) x :=
  Filter.Tendsto.matrix_transpose hA

protected lemma Extensions.ContinuousAt.matrix_vecMulVec
    (hw : ContinuousAt w x) (hv : ContinuousAt v x) :
    ContinuousAt (fun x => vecMulVec (w x) (v x)) x :=
  Filter.Tendsto.matrix_vecMulVec hw hv

protected lemma Extensions.ContinuousAt.matrix_mul [Fintype n]
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun x => A x * B x) x :=
  Filter.Tendsto.matrix_mul hA hB

protected lemma Extensions.ContinuousAt.matrix_mulVec [Fintype n]
    (hA : ContinuousAt A x) (hv : ContinuousAt v x) :
    ContinuousAt (fun x => A x *ᵥ v x) x :=
  Filter.Tendsto.matrix_mulVec hA hv

protected lemma Extensions.ContinuousAt.matrix_vecMul [Fintype m]
    (hw : ContinuousAt w x) (hA : ContinuousAt A x) :
    ContinuousAt (fun x => w x ᵥ* A x) x :=
  Filter.Tendsto.matrix_vecMul hw hA

protected lemma Extensions.ContinuousAt.dotProduct [Fintype n]
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun x => u x ⬝ᵥ v x) x :=
  Filter.Tendsto.dotProduct hu hv

protected lemma Extensions.ContinuousAt.matrix_trace [Fintype n]
    (hC : ContinuousAt C x) :
    ContinuousAt (fun x => (C x).trace) x :=
  Filter.Tendsto.matrix_trace hC

protected lemma Extensions.ContinuousAt.matrix_det [Fintype n] [DecidableEq n]
    (hC : ContinuousAt C x) :
    ContinuousAt (fun x => (C x).det) x :=
  Filter.Tendsto.matrix_det hC

protected lemma Extensions.ContinuousOn.matrix_elem
    (hA : ContinuousOn A s) (i : m) (j : n) :
    ContinuousOn (fun x => A x i j) s :=
  fun x hx => Filter.Tendsto.matrix_elem (hA x hx) i j

protected lemma Extensions.ContinuousOn.matrix_col
    (hA : ContinuousOn A s) (j : n) :
    ContinuousOn (fun x => (A x).col j) s :=
  fun x hx => Filter.Tendsto.matrix_col (hA x hx) j

protected lemma Extensions.ContinuousOn.matrix_submatrix
    (hA : ContinuousOn A s) (r : k → m) (c : k' → n) :
    ContinuousOn (fun x => (A x).submatrix r c) s :=
  fun x hx => Filter.Tendsto.matrix_submatrix (hA x hx) r c

protected lemma Extensions.ContinuousOn.matrix_transpose
    (hA : ContinuousOn A s) :
    ContinuousOn (fun x => (A x)ᵀ) s :=
  fun x hx => Filter.Tendsto.matrix_transpose (hA x hx)

protected lemma Extensions.ContinuousOn.matrix_vecMulVec
    (hw : ContinuousOn w s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => vecMulVec (w x) (v x)) s :=
  fun x hx => Filter.Tendsto.matrix_vecMulVec (hw x hx) (hv x hx)

protected lemma Extensions.ContinuousOn.matrix_mul [Fintype n]
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun x => A x * B x) s :=
  fun x hx => Filter.Tendsto.matrix_mul (hA x hx) (hB x hx)

protected lemma Extensions.ContinuousOn.matrix_mulVec [Fintype n]
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => A x *ᵥ v x) s :=
  fun x hx => Filter.Tendsto.matrix_mulVec (hA x hx) (hv x hx)

protected lemma Extensions.ContinuousOn.matrix_vecMul [Fintype m]
    (hw : ContinuousOn w s) (hA : ContinuousOn A s) :
    ContinuousOn (fun x => w x ᵥ* A x) s :=
  fun x hx => Filter.Tendsto.matrix_vecMul (hw x hx) (hA x hx)

protected lemma Extensions.ContinuousOn.dotProduct [Fintype n]
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => u x ⬝ᵥ v x) s :=
  fun x hx => Filter.Tendsto.dotProduct (hu x hx) (hv x hx)

protected lemma Extensions.ContinuousOn.matrix_trace [Fintype n]
    (hC : ContinuousOn C s) :
    ContinuousOn (fun x => (C x).trace) s :=
  fun x hx => Filter.Tendsto.matrix_trace (hC x hx)

protected lemma Extensions.ContinuousOn.matrix_det [Fintype n] [DecidableEq n]
    (hC : ContinuousOn C s) :
    ContinuousOn (fun x => (C x).det) s :=
  fun x hx => Filter.Tendsto.matrix_det (hC x hx)

lemma continuousWithinAt_matrix :
    ContinuousWithinAt A s x ↔ ∀ i j, ContinuousWithinAt (fun x => A x i j) s x :=
  tendsto_matrix

lemma continuousAt_matrix :
    ContinuousAt A x ↔ ∀ i j, ContinuousAt (fun x => A x i j) x :=
  tendsto_matrix

lemma continuousOn_matrix :
    ContinuousOn A s ↔ ∀ i j, ContinuousOn (fun x => A x i j) s :=
  ⟨fun h => h.matrix_elem,
   fun h x hx => continuousWithinAt_matrix.mpr fun i j => h i j x hx⟩

variable [Fintype n] [DecidableEq n]

protected lemma Extensions.ContinuousWithinAt.matrix_inv
    (hC : ContinuousWithinAt C s x) (hd : (C x).det ≠ 0) :
    ContinuousWithinAt (fun x => (C x)⁻¹) s x :=
  Filter.Tendsto.matrix_inv hC hd

protected lemma Extensions.ContinuousAt.matrix_inv
    (hC : ContinuousAt C x) (hd : (C x).det ≠ 0) :
    ContinuousAt (fun x => (C x)⁻¹) x :=
  Filter.Tendsto.matrix_inv hC hd

protected lemma Extensions.ContinuousOn.matrix_inv
    (hC : ContinuousOn C s) (hd : ∀ x ∈ s, (C x).det ≠ 0) :
    ContinuousOn (fun x => (C x)⁻¹) s :=
  fun x hx => (hC x hx).matrix_inv (hd x hx)

protected lemma Extensions.Continuous.matrix_inv
    (hC : Continuous C) (hd : ∀ x, (C x).det ≠ 0) :
    Continuous (fun x => (C x)⁻¹) :=
  continuous_iff_continuousAt.mpr fun x => hC.continuousAt.matrix_inv (hd x)

end RealMatrix

section Norm

open scoped Matrix.Norms.Elementwise

section GeneralIndex

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

lemma norm_dotProduct_le_card (v w : n → ℝ) :
    ‖v ⬝ᵥ w‖ ≤ Fintype.card n * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ ∑ _i : n, ‖v‖ * ‖w‖ := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

lemma norm_vecMulVec_le (v : m → ℝ) (w : n → ℝ) : ‖vecMulVec v w‖ ≤ ‖v‖ * ‖w‖ := by
  refine (Matrix.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i j => ?_
  rw [vecMulVec_apply, norm_mul]
  exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w j) (norm_nonneg _) (norm_nonneg _)

variable (A : Matrix m n ℝ)

lemma norm_row_le (i : m) : ‖A i‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => A.norm_entry_le_entrywise_sup_norm

lemma norm_col_le (j : n) : ‖A.col j‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => A.norm_entry_le_entrywise_sup_norm

lemma norm_mulVec_le_card (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ Fintype.card n * ‖A‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (norm_dotProduct_le_card (A i) v).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_row_le ..) (Nat.cast_nonneg _)) (norm_nonneg _))

lemma norm_mat_mul_le_card (B : Matrix n k ℝ) :
    ‖A * B‖ ≤ Fintype.card n * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  exact (norm_dotProduct_le_card (A i) (B.col j)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_row_le ..) (Nat.cast_nonneg _))
      (norm_col_le ..) (norm_nonneg _) (by positivity))

end GeneralIndex

variable {m n k : ℕ}

lemma norm_dotProduct_le (v w : V n) : ‖v ⬝ᵥ w‖ ≤ n * ‖v‖ * ‖w‖ := by
  simpa only [Fintype.card_fin] using norm_dotProduct_le_card v w

lemma norm_mulVec_le (A : Mat m n) (v : V n) : ‖A *ᵥ v‖ ≤ n * ‖A‖ * ‖v‖ := by
  simpa only [Fintype.card_fin] using norm_mulVec_le_card A v

lemma norm_mat_mul_le (A : Mat m n) (B : Mat n k) : ‖A * B‖ ≤ n * ‖A‖ * ‖B‖ := by
  simpa only [Fintype.card_fin] using norm_mat_mul_le_card A B

lemma abs_bil_le (g : Mat n n) (v w : V n) :
    |bil g v w| ≤ (n : ℝ) ^ 2 * ‖g‖ * ‖v‖ * ‖w‖ := by
  calc
    _ ≤ n * ‖v‖ * ‖g *ᵥ w‖ := norm_dotProduct_le v _
    _ ≤ n * ‖v‖ * (n * ‖g‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (norm_mulVec_le ..) (by positivity)
    _ = _ := by rw [sq]; ac_rfl

lemma norm_pull_le (g : Mat n n) (A : Mat n m) :
    ‖pull g A‖ ≤ (n : ℝ) ^ 2 * ‖g‖ * ‖A‖ ^ 2 := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [pull_apply, Real.norm_eq_abs, sq ‖A‖, ← mul_assoc]
  exact (abs_bil_le ..).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_col_le ..) (by positivity))
      (norm_col_le ..) (norm_nonneg _) (by positivity))

end Norm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
