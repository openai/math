module

public import OAI.Analysis.MatrixNorm.InversePair
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues

/-!
# Square singular value decomposition

The invertible matrices admit a logarithmic singular value decomposition.
The compactness of unitary matrices extends the decomposition to all square
complex matrices.
-/

public section

namespace OAI.LinearAlgebra

open Matrix OAI.Analysis.MatrixNorm OAI.NumberTheory.Transcendence.Schanuel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Elementwise

open Filter Topology

lemma dense_isUnit_matrix : Dense {A : Matrix ι ι ℂ | IsUnit A} := by
  intro A
  have hc : Continuous fun z : ℂ => algebraMap ℂ (Matrix ι ι ℂ) z - (-A) := by
    simp only [Algebra.algebraMap_eq_smul_one]; fun_prop
  have hn : (spectrum ℂ (-A))ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsNE_le_cofinite _ (by simpa using Matrix.finite_spectrum (-A))
  have h := hc.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto
  rw [map_zero, sub_neg_eq_add, zero_add] at h
  exact mem_closure_of_tendsto h (eventually_mem_set.mpr hn |>.mono fun _ hz =>
    spectrum.notMem_iff.mp hz)

/-- Unsorted SVD including rank-deficient inputs. -/
lemma exists_square_svd (A : Matrix ι ι ℂ) :
    ∃ (U V : Matrix ι ι ℂ) (f : ι → ℝ), InversePair U Uᴴ ∧ InversePair V Vᴴ ∧
      (∀ i, 0 ≤ f i) ∧ U * diagonal (fun i => (f i : ℂ)) = A * V := by
  let K := {U : Matrix ι ι ℂ | U * Uᴴ = 1}
  have hc : IsCompact K := by
    apply (isCompact_closedBall 0 1).of_isClosed_subset
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro U hU
      rw [Metric.mem_closedBall, dist_zero_right]
      exact entrywise_sup_norm_bound_of_unitary ⟨(InversePair.of_right hU).left,hU⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let g (B : Matrix ι ι ℂ) := diagonal (fun i => (‖B i i‖ : ℂ))
  have cg : Continuous g := by unfold g; fun_prop
  let D := {p : Matrix ι ι ℂ × K × K |
    p.2.1.1 * g (p.2.1.1ᴴ * (p.1 * p.2.2.1)) = p.1 * p.2.2.1}
  have hD : IsClosed (Prod.fst '' D) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_eq (by fun_prop) (by fun_prop))
  suffices A ∈ Prod.fst '' D by
    obtain ⟨⟨_,⟨U,hU⟩,⟨V,hV⟩⟩,h,rfl⟩ := this
    exact ⟨U,V,_,InversePair.of_right hU,InversePair.of_right hV,fun _ => norm_nonneg _,h⟩
  apply closure_minimal _ hD (dense_isUnit_matrix A)
  intro B hB
  obtain ⟨s⟩ := Spectrum.LogSVD.nonempty (InversePair.of_isUnit hB).bijective_mulVec.surjective
  have hv : s.rightᴴ ∈ K := by
    change _ * _ = 1
    rw [conjTranspose_conjTranspose, s.mul_right]
  refine ⟨⟨B,⟨s.left,s.left_mul⟩,⟨s.rightᴴ,hv⟩⟩,?_,rfl⟩
  have he : B * s.rightᴴ = s.left * Spectrum.keys s.pitch := by
    conv_lhs => lhs; rw [s.eq_mul]
    rw [Matrix.mul_assoc, s.right_mul, mul_one]
  change s.left * g (s.leftᴴ * (B * s.rightᴴ)) = _
  rw [he, ← Matrix.mul_assoc, s.mul_left, one_mul]
  refine congrArg _ ?_
  simp [g, Spectrum.keys, -Complex.ofReal_exp]

end OAI.LinearAlgebra
