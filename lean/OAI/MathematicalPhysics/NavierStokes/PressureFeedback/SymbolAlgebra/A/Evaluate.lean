module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SymbolAlgebra.Definition
public import OAI.Analysis.AsymptoticField.GaugeSpace.SingleLayerEquation
public import OAI.Analysis.AsymptoticField.Matrix
public import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Pointwise matrix and vector evaluation

Streamline going from identities over the symbol algebra to pointwise
identities (and back). Use e.g. `A.mat p M` to evaluate at `p`; `simp`
propagates through basic operations; switch to components with
`A.mat_apply`.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SymbolAlgebra.A

open Set Analysis.AsymptoticField DifferentialLayer Matrix
open scoped Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {D : Dom I}

section
variable (p : Pt I) (u v : Vec (A D)) (M N : Mat3 (A D))

/-- Evaluate a vector of symbols componentwise. -/
def vec (p : Pt I) (u : Vec (A D)) : AsymptoticVector3 := fun i => u i p

/-- Evaluate a matrix of symbols componentwise. -/
def mat (p : Pt I) (M : Mat3 (A D)) : AsymptoticMatrix3 := Matrix.of fun i j => M i j p

theorem vec_apply (i) : vec p u i = u i p := rfl

theorem mat_apply (i j) : mat p M i j = M i j p := rfl

@[simp] theorem vec_zero : vec p (0 : Vec (A D)) = 0 := rfl
@[simp] theorem vec_add : vec p (u + v) = vec p u + vec p v := rfl
@[simp] theorem vec_neg : vec p (-u) = -vec p u := rfl
@[simp] theorem vec_sub : vec p (u - v) = vec p u - vec p v := by simp [sub_eq_add_neg]
@[simp] theorem vec_smul (a : A D) : vec p (a • u) = a p • vec p u := rfl
@[simp] theorem vec_smul_const (x : 𝓡) : vec p (x • u) = x • vec p u := rfl
@[simp] theorem vec_smul_rat (x : ℚ) : vec p (x • u) = x • vec p u :=
  funext fun i => rat_smul_apply (u i) _ x

@[simp] theorem dotProduct_apply : (u ⬝ᵥ v) p = vec p u ⬝ᵥ vec p v :=
  (eval p).toRingHom.map_dotProduct u v

@[simp] theorem mat_zero : mat p (0 : Mat3 (A D)) = 0 := rfl
@[simp] theorem mat_one : mat p (1 : Mat3 (A D)) = 1 :=
  map_one (eval p).toRingHom.mapMatrix

@[simp] theorem mat_add : mat p (M + N) = mat p M + mat p N := rfl
@[simp] theorem mat_neg : mat p (-M) = -mat p M := rfl
@[simp] theorem mat_sub : mat p (M - N) = mat p M - mat p N := by simp [sub_eq_add_neg]
@[simp] theorem mat_smul (a : A D) : mat p (a • M) = a p • mat p M := rfl
@[simp] theorem mat_smul_const (x : 𝓡) : mat p (x • M) = x • mat p M := rfl

@[simp] theorem mat_smul_rat (x : ℚ) : mat p (x • M) = x • mat p M :=
  Matrix.ext fun i j => rat_smul_apply (M i j) _ x

@[simp] theorem mat_transpose : mat p Mᵀ = (mat p M)ᵀ := rfl
@[simp] theorem mat_vecMulVec :
    mat p (vecMulVec u v) = Matrix.vecMulVec (vec p u) (vec p v) := rfl

@[simp] theorem mat_mul : mat p (M * N) = mat p M * mat p N :=
  map_mul (eval p).toRingHom.mapMatrix M N

@[simp] theorem vec_mulVec : vec p (M *ᵥ u) = mat p M *ᵥ vec p u :=
  funext ((eval p).toRingHom.map_mulVec M u)

@[simp] theorem mat_adjugate : mat p M.adjugate = (mat p M).adjugate :=
  (eval p).toRingHom.map_adjugate M

@[simp] theorem det_apply : M.det p = (mat p M).det :=
  (eval p).toRingHom.map_det M

@[simp] theorem trace_apply : M.trace p = (mat p M).trace :=
  sum_apply p _ _

theorem norm_vec_le : ‖vec p u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonempty _).mpr fun i =>
    (norm_apply_le (u i) p).trans (norm_le_pi_norm u i)

theorem norm_mat_le : ‖mat p M‖ ≤ ‖M‖ :=
  (Matrix.norm_le_iff (norm_nonneg _)).mpr fun i j =>
    (norm_apply_le (M i j) p).trans (M.norm_entry_le_entrywise_sup_norm)

theorem norm_le_iff_vec {r : ℝ} : ‖u‖ ≤ r ↔ ∀ p ∈ D.S, ‖vec p u‖ ≤ r :=
  ⟨fun h p _ => (norm_vec_le p u).trans h, fun h =>
    (pi_norm_le_iff_of_nonempty _).mpr fun i => A.norm_le_iff.mpr fun p hp =>
      (norm_le_pi_norm (vec p u) i).trans (h p hp)⟩

theorem norm_le_iff_mat {r : ℝ} : ‖M‖ ≤ r ↔ ∀ p ∈ D.S, ‖mat p M‖ ≤ r := by
  refine ⟨fun h p _ => (norm_mat_le p M).trans h, fun h => ?_⟩
  have hr := (norm_nonneg _).trans (h _ D.base_mem)
  exact (Matrix.norm_le_iff hr).mpr fun i j =>
    A.norm_le_iff.mpr fun p hp =>
      ((mat p M).norm_entry_le_entrywise_sup_norm (i := i) (j := j)).trans (h p hp)

@[simp] theorem vec_sum {J : Type*} (s : Finset J) (f : J → Vec (A D)) :
    vec p (∑ j ∈ s, f j) = ∑ j ∈ s, vec p (f j) := by
  funext i
  simp [vec_apply]

@[simp] theorem mat_sum {J : Type*} (s : Finset J) (f : J → Mat3 (A D)) :
    mat p (∑ j ∈ s, f j) = ∑ j ∈ s, mat p (f j) :=
  map_sum (eval p).toRingHom.mapMatrix f s

end

/-! ## Calculus of vector and matrix symbols -/

variable (u : Vec (A D)) (M : Mat3 (A D)) {p : Pt I}

@[fun_prop] theorem reg_vec : RegularOn (fun p => vec p u) D.S :=
  .pi (fun i => (u i).reg)

@[fun_prop] theorem reg_mat : RegularOn (fun p => mat p M) D.S :=
  .of_entry (fun i j => (M i j).reg)

theorem jet_vec (hp : p ∈ D.S) :
    JetBound D.dirs (fun p => vec p u) p ‖u‖ :=
  JetBound.pi (norm_nonneg _) fun i => ((u i).jet hp).mono (norm_le_pi_norm u i)

theorem jet_mat (hp : p ∈ D.S) :
    JetBound D.dirs (fun p => mat p M) p ‖M‖ :=
  JetBound.pi (norm_nonneg _) fun i => JetBound.pi (norm_nonneg _) fun j =>
    ((M i j).jet hp).mono M.norm_entry_le_entrywise_sup_norm

end PressureFeedback.SymbolAlgebra.A

end

end OAI.MathematicalPhysics.NavierStokes
