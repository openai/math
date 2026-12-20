module
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import OAI.NumberTheory.BSD.C09.Quaternion.Frobenius
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Topological and metric instances on Hermitian matrices
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Herm
open scoped Matrix.Norms.Frobenius Matrix Topology
open Topology

variable {ι κ R S T X : Type*}

instance [Finite ι] [Star R] [Countable R] : Countable (Herm ι R) := by
  let : Countable (Matrix ι ι R) := inferInstanceAs (Countable (ι → ι → R))
  exact mat_injective.countable

instance [Finite ι] [DivisionRing S] [Star S] [TrivialStar S]
    [AddCommGroup R] [StarAddMonoid R] [Module S R] [StarModule S R] [FiniteDimensional S R] :
    FiniteDimensional S (Herm ι R) := by
  let := Fintype.ofFinite ι
  exact FiniteDimensional.of_injective (matLin S) mat_injective

section
variable [Star R] [TopologicalSpace R]

instance : TopologicalSpace (Herm ι R) := .induced mat inferInstance

instance : MeasurableSpace (Herm ι R) := borel _

instance : BorelSpace (Herm ι R) := ⟨rfl⟩

theorem isEmbedding_mat : IsEmbedding (mat : Herm ι R → _) := ⟨⟨rfl⟩, mat_injective⟩

instance [Finite ι] [DiscreteTopology R] : DiscreteTopology (Herm ι R) :=
  isEmbedding_mat.discreteTopology

instance [T2Space R] : T2Space (Herm ι R) := isEmbedding_mat.t2Space

instance [Countable ι] [SecondCountableTopology R] : SecondCountableTopology (Herm ι R) :=
  letI : SecondCountableTopology (Matrix ι ι R) := inferInstanceAs (SecondCountableTopology (ι → ι → R))
  isEmbedding_mat.secondCountableTopology

@[fun_prop] theorem continuous_mat : Continuous (mat : Herm ι R → _) :=
  isEmbedding_mat.continuous

@[fun_prop] theorem continuous_apply (i j : ι) : Continuous fun A : Herm ι R => A i j :=
  continuous_mat.matrix_elem i j

theorem continuous_iff [TopologicalSpace X] {f : X → Herm ι R} :
    Continuous f ↔ ∀ i j, Continuous (fun x => f x i j) := by
  refine ⟨fun h i j => (continuous_apply i j).comp h, fun h => ?_⟩
  rw [isEmbedding_mat.continuous_iff]
  exact continuous_matrix h

@[fun_prop] theorem continuous_mk [TopologicalSpace X] {f : X → Matrix ι ι R}
    (hf : Continuous f) (h : ∀ x, (f x).IsHermitian) :
    Continuous fun x => (⟨f x, h x⟩ : Herm ι R) :=
  isEmbedding_mat.continuous_iff.mpr hf

theorem tendsto_nhds_iff {f : X → Herm ι R} {l : Filter X} {A : Herm ι R} :
    Filter.Tendsto f l (𝓝 A) ↔ ∀ i j, Filter.Tendsto (fun x => f x i j) l (𝓝 (A i j)) := by
  rw [isEmbedding_mat.tendsto_nhds_iff]
  change Filter.Tendsto (fun x i j => f x i j) l (𝓝 (fun i j => A i j)) ↔ _
  simp only [tendsto_pi_nhds]

theorem isClosedEmbedding_mat [ContinuousStar R] [T2Space R] :
    IsClosedEmbedding (mat : Herm ι R → _) where
  toIsEmbedding := isEmbedding_mat
  isClosed_range := by
    rw [show Set.range (mat : Herm ι R → _) = {A | Aᴴ = A} from Set.ext fun A =>
      ⟨by rintro ⟨B, rfl⟩; exact B.herm, fun h => ⟨⟨A, h⟩, rfl⟩⟩]
    exact isClosed_eq (by fun_prop) continuous_id'

end

instance [AddCommGroup R] [StarAddMonoid R] [TopologicalSpace R] [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup (Herm ι R) where
  continuous_add := continuous_iff.mpr fun i j =>
    ((continuous_apply i j).comp continuous_fst).add ((continuous_apply i j).comp continuous_snd)
  continuous_neg := continuous_iff.mpr fun i j => (continuous_apply i j).neg

instance [Star R] [Star S] [TrivialStar S] [SMul S R] [StarModule S R]
    [TopologicalSpace R] [TopologicalSpace S] [ContinuousSMul S R] :
    ContinuousSMul S (Herm ι R) where
  continuous_smul := continuous_iff.mpr fun i j =>
    continuous_fst.smul ((continuous_apply i j).comp continuous_snd)

section
variable [SeminormedAddCommGroup R] [StarAddMonoid R]

instance [Finite ι] : SeminormedAddCommGroup (Herm ι R) :=
  letI := Fintype.ofFinite ι
  let g : SeminormedAddCommGroup (Herm ι R) := .induced _ _ matAdd
  { g with toUniformSpace := { g.toUniformSpace with toTopologicalSpace := inferInstance } }

instance [Finite ι] [NormedField S] [Star S] [TrivialStar S]
    [NormedSpace S R] [StarModule S R] : NormedSpace S (Herm ι R) :=
  letI := Fintype.ofFinite ι
  fast_instance% .induced _ _ _ (matLin S)

theorem norm_eq [g : Fintype ι] (A : Herm ι R) : ‖A‖ = ‖A.mat‖ := by
  conv => rhs; rw [show g = Fintype.ofFinite ι from Subsingleton.elim ..]
  rfl

theorem norm_sq [Fintype ι] (A : Herm ι R) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [norm_eq, Matrix.frobenius_norm_sq]

theorem norm_apply_le [Finite ι] (A : Herm ι R) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let := Fintype.ofFinite ι
  rw [norm_eq]
  exact Matrix.norm_apply_le_frobenius ..

variable [InnerProductSpace ℝ R] [StarModule ℝ R]

instance [Finite ι] : InnerProductSpace ℝ (Herm ι R) :=
  letI := Fintype.ofFinite ι
  fast_instance% .induced (matLin ℝ)

theorem inner_eq [g : Fintype ι] (A B : Herm ι R) : inner ℝ A B = inner ℝ A.mat B.mat := by
  conv => rhs; rw [show g = Fintype.ofFinite ι from Subsingleton.elim ..]
  rfl

theorem inner_eq_sum [Fintype ι] (A B : Herm ι R) :
    inner ℝ A B = ∑ i, ∑ j, inner ℝ (A i j) (B i j) := by
  rw [inner_eq, Matrix.frobenius_inner]

end

instance [Finite ι] [NormedAddCommGroup R] [StarAddMonoid R] : NormedAddCommGroup (Herm ι R) :=
  letI := Fintype.ofFinite ι
  fast_instance% .induced _ _ matAdd mat_injective

section
variable [Fintype ι] (A B : Herm ι ℝ)

theorem inner_eq_trace : inner ℝ A B = (A.mat * B.mat).trace := by
  simp only [inner_eq_sum, Real.inner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  congr! 2 with i _ j
  rw [B.symm i j, mul_comm]

theorem inner_one : inner ℝ A 1 = A.trace := by
  classical
  rw [inner_eq_trace, mat_one, mul_one, trace_eq]

end

section Operations
variable [TopologicalSpace R]

@[fun_prop] theorem continuous_res [Star R] (f : κ → ι) :
    Continuous fun A : Herm ι R => A.res f :=
  continuous_iff.mpr fun _ _ => continuous_apply _ _

@[fun_prop] theorem continuous_reindex [Star R] (e : ι ≃ κ) :
    Continuous fun A : Herm ι R => A.reindex e :=
  continuous_res _

@[fun_prop] theorem continuous_cast [CommRing R] [StarRing R]
    (S : Type*) [Ring S] [StarRing S] [Algebra R S] [StarModule R S]
    [TopologicalSpace S] [ContinuousSMul R S] :
    Continuous fun A : Herm ι R => A.cast S :=
  continuous_iff.mpr fun i j => (continuous_algebraMap _ _).comp (continuous_apply i j)

section
variable [Ring R] [StarRing R]

@[fun_prop] theorem continuous_diag [TrivialStar R] : Continuous (diag : (ι → R) → _) := by
  classical
  rw [continuous_iff]
  intro i j
  simp only [diag_apply]
  split <;> fun_prop

@[fun_prop] theorem continuous_block [TopologicalSpace X] {A : X → Herm ι R} {B : X → Herm κ R}
    (h : Continuous A) (k : Continuous B) : Continuous fun x => (A x).block (B x) :=
  continuous_iff.mpr (by
    rintro (i|i) (j|j)
    · exact (continuous_apply i j).comp h
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply i j).comp k)

@[fun_prop] theorem continuous_pad (e : ι ↪ κ) :
    Continuous fun A : Herm ι R => A.pad e := by unfold pad; fun_prop

variable [IsTopologicalRing R]

@[fun_prop] theorem continuous_trace [Finite ι] : Continuous (trace : Herm ι R → _) := by
  let := Fintype.ofFinite ι
  simp_rw [show (trace : Herm ι R → _) = _ from funext trace_eq]
  fun_prop

variable [ContinuousStar R]

@[fun_prop] theorem continuous_outer : Continuous (outer : (ι → R) → _) := by
  rw [continuous_iff]
  simp only [outer_apply]
  intro i j
  fun_prop

@[fun_prop] theorem continuous_push [Finite ι] [TopologicalSpace X]
    {A : X → Herm ι R} {M : X → Matrix κ ι R} (h : Continuous A) (k : Continuous M) :
    Continuous fun x => (A x).push (M x) := by
  let := Fintype.ofFinite ι
  rw [isEmbedding_mat.continuous_iff]
  simp only [Function.comp_def, mat_push]
  fun_prop

@[fun_prop] theorem continuous_quad [Finite ι] [TopologicalSpace X]
    {A : X → Herm ι R} {v : X → ι → R} (h : Continuous A) (k : Continuous v) :
    Continuous fun x => (A x).quad (v x) := by
  let := Fintype.ofFinite ι
  simp only [quad_eq]
  fun_prop

end

section
variable [CommRing R] [StarRing R] [IsTopologicalRing R] [Finite ι]

@[fun_prop] theorem continuous_det : Continuous (det : Herm ι R → _) := by
  classical
  let := Fintype.ofFinite ι
  rw [show (det : Herm ι R → _) = _ from funext det_eq]
  fun_prop

end

@[fun_prop] theorem continuousAt_inv [Field R] [StarRing R] [IsTopologicalRing R]
    [ContinuousInv₀ R] [Finite ι] {A : Herm ι R} (h : A.det ≠ 0) :
    ContinuousAt Inv.inv A := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq] at h
  rw [isEmbedding_mat.continuousAt_iff]
  simp only [Function.comp_def, mat_inv]
  refine (continuousAt_matrix_inv A.mat ?_).comp continuous_mat.continuousAt
  simpa only [show (Ring.inverse : R → R) = Inv.inv from funext Ring.inverse_eq_inv] using
    continuousAt_inv₀ h

end Operations

end OAI.NumberTheory.BSD.Herm
