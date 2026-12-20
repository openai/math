module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.QMat.Analysis

/-!
# Frobenius inner product space of Hermitian matrices

Also proves antisymmetry of the Loewner order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

open Filter Topology
open scoped RealInnerProductSpace

namespace HMat

variable {ι κ : Type}

instance : NormedAddCommGroup (HMat ι) :=
  NormedAddCommGroup.induced _ _ matLinear mat_injective

instance : InnerProductSpace ℝ (HMat ι) :=
  InnerProductSpace.induced matLinear

instance [Finite ι] : FiniteDimensional ℝ (HMat ι) :=
  FiniteDimensional.of_injective matLinear mat_injective

instance [Finite ι] : ProperSpace (HMat ι) :=
  FiniteDimensional.proper ℝ _

@[simp] theorem norm_mat (A : HMat ι) : ‖A.mat‖ = ‖A‖ := rfl

@[simp] theorem inner_mat (A B : HMat ι) : ⟪A.mat, B.mat⟫ = ⟪A, B⟫ := rfl

theorem inner_eq_tr (A B : HMat ι) : ⟪A, B⟫ = (A.mat * B.mat).tr := by
  rw [← inner_mat, QMat.inner_def, adj_mat]

theorem norm_entry_le (A : HMat ι) (i j) : ‖A i j‖ ≤ ‖A‖ :=
  A.mat.norm_entry_le i j

theorem mat_isometry : Isometry (mat : HMat ι → QMat ι ι) := fun _ _ => rfl

def matL : HMat ι →L[ℝ] QMat ι ι :=
  ⟨matLinear, mat_isometry.continuous⟩

@[simp] theorem matL_apply (A : HMat ι) : matL A = A.mat := rfl

section Continuity

variable {X : Type*}

theorem tendsto_iff_mat {f : X → HMat ι} {l : Filter X} {A : HMat ι} :
    Tendsto f l (𝓝 A) ↔ Tendsto (fun x => (f x).mat) l (𝓝 A.mat) :=
  mat_isometry.tendsto_nhds_iff

theorem continuous_iff_mat [TopologicalSpace X] {f : X → HMat ι} :
    Continuous f ↔ Continuous (fun x => (f x).mat) :=
  mat_isometry.isEmbedding.isInducing.continuous_iff

@[fun_prop] theorem continuous_mat : Continuous (mat : HMat ι → QMat ι ι) :=
  matL.continuous

@[fun_prop] theorem continuous_diagonal (i : ι) :
    Continuous (fun A : HMat ι => A.diagonal i) :=
  Quaternion.continuous_re.comp ((QMat.continuous_entry i i).comp continuous_mat)

@[fun_prop] theorem continuous_tr [Finite ι] : Continuous (tr : HMat ι → ℝ) :=
  QMat.continuous_tr.comp continuous_mat

@[fun_prop] theorem continuous_quad :
    Continuous (fun p : HMat ι × QCol ι => p.1.quad p.2) := by
  unfold quad
  fun_prop

@[fun_prop] theorem continuous_pull :
    Continuous (fun p : HMat ι × QMat ι κ => p.1.pull p.2) := by
  rw [continuous_iff_mat]
  simp only [mat_pull]
  fun_prop

@[fun_prop] theorem continuous_push :
    Continuous (fun p : HMat ι × QMat κ ι => p.1.push p.2) := by
  rw [continuous_iff_mat]
  simp only [mat_push]
  fun_prop

@[fun_prop] theorem continuous_select [Finite κ] (f : κ → ι) :
    Continuous (fun A : HMat ι => A.select f) := by
  unfold select
  fun_prop

@[fun_prop] theorem continuous_restr (s : Finset ι) :
    Continuous (fun A : HMat ι => A.restr s) :=
  continuous_select _

@[fun_prop] theorem continuous_scalar : Continuous scalar := by
  rw [continuous_iff_mat]
  simp only [mat_scalar, QMat.scalar_real]
  fun_prop

theorem _root_.Filter.Tendsto.hmat_mat {f : X → HMat ι} {l : Filter X} {A}
    (hf : Tendsto f l (𝓝 A)) :
    Tendsto (fun x => (f x).mat) l (𝓝 A.mat) :=
  tendsto_iff_mat.mp hf

end Continuity

end HMat

variable {ι κ : Type} {X : Type*}

namespace QMat

@[fun_prop] theorem continuous_sq : Continuous (sq : QMat ι κ → HMat κ) := by
  rw [HMat.continuous_iff_mat]
  simp only [HMat.mat_sq]
  fun_prop

@[fun_prop] theorem continuous_cov : Continuous (cov : QMat ι κ → HMat ι) := by
  rw [HMat.continuous_iff_mat]
  simp only [HMat.mat_cov]
  fun_prop

@[fun_prop] theorem continuous_herm : Continuous (herm : QMat ι ι → HMat ι) := by
  rw [HMat.continuous_iff_mat]
  simp only [HMat.mat_herm]
  fun_prop

theorem tendsto_iff_apply [Finite ι] [Finite κ] {f : X → QMat ι κ} {l : Filter X} {A} :
    Tendsto f l (𝓝 A) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (A i j)) := by
  constructor
  · exact fun h i j => h.qmat_entry i j
  · intro h
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    have H (B : QMat ι κ) : ∑ i, ∑ j, single i j (B i j) = B :=
      sum_single (rows_univ _) (cols_univ _)
    have t : Tendsto (fun x => ∑ i, ∑ j, single i j (f x i j)) l
        (𝓝 (∑ i, ∑ j, single i j (A i j))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((continuous_single i j).continuousAt.tendsto.comp (h i j) :)
    simpa only [H] using t

theorem continuous_iff_apply [Finite ι] [Finite κ] [TopologicalSpace X] {f : X → QMat ι κ} :
    Continuous f ↔ ∀ i j, Continuous (fun x => f x i j) := by
  constructor
  · exact fun h i j => (continuous_entry i j).comp h
  · exact fun h => continuous_iff_continuousAt.mpr fun _ =>
      tendsto_iff_apply.mpr fun i j => (h i j).continuousAt

@[fun_prop] theorem continuous_diag [Finite ι] : Continuous (diag : (ι → ℍ) → QMat ι ι) := by
  classical
  refine continuous_iff_apply.mpr fun i j => ?_
  simp only [diag_apply]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    fun_prop

end QMat

namespace HMat

theorem tendsto_iff_apply [Finite ι] {f : X → HMat ι} {l : Filter X} {A} :
    Tendsto f l (𝓝 A) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (A i j)) :=
  tendsto_iff_mat.trans QMat.tendsto_iff_apply

theorem continuous_iff_apply [Finite ι] [TopologicalSpace X] {f : X → HMat ι} :
    Continuous f ↔ ∀ i j, Continuous (fun x => f x i j) :=
  continuous_iff_mat.trans QMat.continuous_iff_apply

@[fun_prop] theorem continuous_diag [Finite ι] : Continuous (diag : (ι → ℝ) → HMat ι) := by
  rw [continuous_iff_mat]
  simp only [mat_diag]
  exact QMat.continuous_diag.comp
    (continuous_pi fun i => Quaternion.continuous_coe.comp (continuous_apply i))

/-- Finite-dimensional subspace supported on given axes. -/
def supported (s : Finset ι) : Submodule ℝ (HMat ι) :=
  (QMat.supported s s).comap matLinear

@[simp] theorem mem_supported {s : Finset ι} {A} :
    A ∈ supported s ↔ A.On s := Iff.rfl

instance (s : Finset ι) : FiniteDimensional ℝ (supported s) :=
  FiniteDimensional.of_injective
    ((matLinear.comp (supported s).subtype).codRestrict
      (QMat.supported s s) (fun x => x.property))
    (fun _ _ h => Subtype.ext (mat_injective (congrArg Subtype.val h)))

theorem isClosed_on (s : Finset ι) : IsClosed {A : HMat ι | A.On s} :=
  (QMat.isClosed_on s).preimage continuous_mat

theorem quad_eq_inner (A : HMat ι) (x : QCol ι) :
    A.quad x = ⟪x, A.mat * x⟫ := by
  rw [quad, QMat.inner_eq_tr, QMat.mul_assoc]

theorem inner_mul_comm (A : HMat ι) (x y : QCol ι) :
    ⟪x, A.mat * y⟫ = ⟪y, A.mat * x⟫ := by
  rw [real_inner_comm, QMat.inner_mul_left, adj_mat]

theorem quad_add (A : HMat ι) (x y : QCol ι) :
    A.quad (x+y) = A.quad x + 2 * ⟪x, A.mat * y⟫ + A.quad y := by
  simp only [quad_eq_inner, QMat.mul_add, inner_add_left, inner_add_right]
  rw [A.inner_mul_comm y x]
  ring

@[simp] theorem quad_smul (A : HMat ι) (t : ℝ) (x : QCol ι) :
    A.quad (t • x) = t ^ 2 * A.quad x := by
  rw [quad_eq_inner, quad_eq_inner, QMat.mul_smul,
    real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]

variable {A : HMat ι}

theorem inner_mul_sq_le (h : 0 ≤ A) (x y : QCol ι) :
    ⟪x, A.mat * y⟫ ^ 2 ≤ A.quad x * A.quad y := by
  have d : discrim (A.quad x) (2 * ⟪x, A.mat * y⟫) (A.quad y) ≤ 0 := by
    refine discrim_le_zero fun t => (quad_nonneg h (t • x + y)).trans_eq ?_
    rw [quad_add, quad_smul, real_inner_smul_left]
    ring
  unfold discrim at d
  linarith only [d]

theorem quad_eq_zero (h : 0 ≤ A) {x : QCol ι} :
    A.quad x = 0 ↔ A.mat * x = 0 := by
  constructor
  · intro hx
    have h' := inner_mul_sq_le h (A.mat * x) x
    rw [hx, mul_zero] at h'
    exact inner_self_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _)))
  · intro hx
    rw [quad_eq_inner, hx, inner_zero_right]

theorem eq_zero_of_quad (h : ∀ x, A.quad x = 0) : A = 0 := by
  have ha : 0 ≤ A := nonneg_iff.mpr fun x => (h x).ge
  apply ext
  apply QMat.ext_col
  intro j
  rw [mat_zero, QMat.zero_mul]
  exact (quad_eq_zero ha).mp (h _)

theorem eq_of_quad {B : HMat ι} (h : ∀ x, A.quad x = B.quad x) : A = B :=
  sub_eq_zero.mp (eq_zero_of_quad fun x => by rw [sub_quad, h, sub_self])

instance : PartialOrder (HMat ι) where
  le_antisymm _ _ h h' := eq_of_quad fun x => (h x).antisymm (h' x)

instance : OrderClosedTopology (HMat ι) where
  isClosed_le' := by
    simp_rw [le_iff, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop)

instance : PosSMulMono ℚ (HMat ι) where
  smul_le_smul_of_nonneg_left q h A B h' := by
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ q B]
    exact smul_le_smul_of_nonneg_left h' (by exact_mod_cast h)

instance : PosSMulStrictMono ℝ (HMat ι) := PosSMulMono.toPosSMulStrictMono
instance : PosSMulStrictMono ℚ (HMat ι) := PosSMulMono.toPosSMulStrictMono

instance : IsStrictOrderedModule ℝ (HMat ι) where
instance : IsStrictOrderedModule ℚ (HMat ι) where

end HMat
end OAI.NumberTheory.BSD.RADCOM
