module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchLattice
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Volume preliminaries

We compare rational bases of the Lie algebra:
* a "reference" one, given by a K-basis of Lie and the number field
  integral basis;
* a Néron basis.

The reference basis has:
* everywhere standard local lattices w.r.t. the K-basis;
* archimedean volume given by the discriminant.
We will then use the product formula on a rational determinant.

In this module we work with the rational basis `refBasis` in K^d
(we will transport to Lie as needed).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open Module BSD NumberField

namespace Volume

variable (K : Type) [Field K] [NumberField K] (d : ℕ)

abbrev Index := Σ _ : Fin d, Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def refBasis : Basis (Index K d) ℚ (Fin d → K) :=
  Pi.basis (fun _ => integralBasis K)

lemma mem_pi {I : Type} [Fintype I] {J E : I → Type} {k : Type} [Field k] [CharZero k]
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (b : ∀ i, Basis (J i) k (E i)) (x : ∀ i, E i) :
    x ∈ Submodule.span ℤ (Set.range (Pi.basis b)) ↔
    ∀ i, x i ∈ Submodule.span ℤ (Set.range (b i)) := by
  simp_rw [Basis.mem_span_iff_repr_mem, Sigma.forall]
  rfl

lemma ref_mem [Places K] (x : Fin d → K) :
    x ∈ Submodule.span ℤ (Set.range (refBasis K d)) ↔
      ∀ v : FPlace K, ∀ i, ‖algebraMap K v.Completion (x i)‖ ≤ 1 := by
  simp_rw [refBasis, mem_pi, mem_span_integralBasis, FPlace.norm_le_one_iff]
  constructor
  · intro h v i
    obtain ⟨z, hz⟩ := h i
    rw [← hz]
    exact v.toPrime.valuation_le_one z
  · intro h i
    apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro p
    obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective p
    exact h v i

section Pi
variable {k I : Type} [Field k] [Fintype I]
variable {J E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]

lemma pi_matrix [DecidableEq I] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (b : ∀ i, Basis (J i) k (E i)) (f : ∀ i, E i →ₗ[k] E i) :
    LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
      (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      Matrix.blockDiagonal' (fun i => LinearMap.toMatrix (b i) (b i) (f i)) := by
  ext ⟨i,a⟩ ⟨j,b'⟩
  rw [LinearMap.toMatrix_apply, Pi.basis_apply]
  by_cases h : i = j
  · subst j; simp [LinearMap.toMatrix_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]; simp [h]

lemma block_det [eI : DecidableEq I] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (M : ∀ i, Matrix (J i) (J i) k) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let := eI
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1
  ext a b
  exact Matrix.blockDiagonal'_apply_eq M i a b

variable [∀ i, Module.Finite k (E i)]

lemma det_pi (f : ∀ i, E i →ₗ[k] E i) :
    LinearMap.det (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      ∏ i, LinearMap.det (f i) := by
  classical
  let b := fun i => Module.finBasis k (E i)
  rw [← LinearMap.det_toMatrix (Pi.basis b), pi_matrix, block_det]
  simp only [LinearMap.det_toMatrix]

lemma trace_pi (f : ∀ i, E i →ₗ[k] E i) :
    LinearMap.trace k _ (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      ∑ i, LinearMap.trace k _ (f i) := by
  classical
  let b := fun i => Module.finBasis k (E i)
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basis b), pi_matrix, Matrix.trace_blockDiagonal']
  simp only [← LinearMap.trace_eq_matrix_trace]

end Pi

lemma trace_arch [Places K] [Fintype (IPlace K)] (x : K) :
    ∑ v : IPlace K, Algebra.trace ℝ v.Completion (algebraMap K _ x) =
      (Algebra.trace ℚ K x : ℝ) := by
  let R := ∀ v : IPlace K, v.Completion
  have : Algebra.IsPushout ℚ ℝ K R := IPlace.isPushout_arch K
  let f := (IsScalarTower.toAlgHom ℚ K R).toLinearMap
  have h : IsBaseChange ℝ f := Algebra.IsPushout.out
  calc
    _ = Algebra.trace ℝ R (algebraMap K R x) := by
      simp_rw [Algebra.trace_apply]
      exact (trace_pi _).symm
    _ = _ := by
      let b := Module.finBasis ℚ K
      rw [Algebra.trace_eq_matrix_trace (h.basis b), Algebra.trace_eq_matrix_trace b]
      simp only [Matrix.trace, Matrix.diag_apply, Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, IsBaseChange.basis_apply]
      change (h.basis b).repr (algebraMap K R x * algebraMap K R (b i)) i = _
      rw [← map_mul]
      exact IsBaseChange.basis_repr_comp_apply b h _ _

lemma bc_det {k E F ι : Type} [Field k] [CharZero k] [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] [Module k F]
    {f : E →ₗ[ℚ] F} (h : IsBaseChange k f)
    [Fintype ι] [DecidableEq ι] (b c : Basis ι ℚ E) :
    (h.basis b).det (h.basis c) = (b.det c : k) := by
  change _ = algebraMap ℚ k _
  rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  rw [Basis.toMatrix_apply, IsBaseChange.basis_apply]
  exact IsBaseChange.basis_repr_comp_apply b h _ _

/-! ## Gram volumes -/

open LinearMap (proj)
open LinearMap (BilinForm)
open LinearMap.BilinForm

section
variable {k : Type} [Field k] {I : Type} [Fintype I] {E : I → Type}
  [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]

def piForm (g : ∀ i, BilinForm k (E i)) : BilinForm k (∀ i, E i) :=
  ∑ i, (g i).comp (proj i) (proj i)

lemma piForm_apply (g : ∀ i, BilinForm k (E i)) (x y : ∀ i, E i) :
    piForm g x y = ∑ i, g i (x i) (y i) := by
  simp [piForm, LinearMap.sum_apply]

lemma det_piForm [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (b : ∀ i, Basis (J i) k (E i)) (g : ∀ i, BilinForm k (E i)) :
    (toMatrix (Pi.basis b) (piForm g)).det =
      ∏ i, (toMatrix (b i) (g i)).det := by
  rw [← block_det]
  congr 1
  ext ⟨i,a⟩ ⟨j,c⟩
  rw [toMatrix_apply, Pi.basis_apply, Pi.basis_apply, piForm_apply,
      Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    by_cases h : i = j
    · subst j; rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq, toMatrix_apply]
    · rw [Pi.single_eq_of_ne h, Matrix.blockDiagonal'_apply_ne _ _ _ h, map_zero]
  · intro j' _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

end

def traceDot (k R : Type) [Field k] [Field R] [Algebra k R] (d : ℕ) :
    BilinForm k (Fin d → R) :=
  piForm fun _ => Algebra.traceForm k R

lemma traceDot_apply (k R : Type) [Field k] [Field R] [Algebra k R] (d : ℕ)
    (x y : Fin d → R) :
    traceDot k R d x y = Algebra.trace k R (∑ i, x i * y i) := by
  rw [traceDot, piForm_apply, map_sum]
  rfl

lemma ref_det :
    (toMatrix (refBasis K d) (traceDot ℚ K d)).det = (discr K : ℚ) ^ d := by
  rw [refBasis, traceDot, det_piForm, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, NumberField.coe_discr]
  congr 1
  unfold Algebra.discr
  congr 1
  ext i j
  rw [toMatrix_apply]
  rfl

section
variable {I J E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [AddCommGroup E] [Module ℝ E]

def vol (g : BilinForm ℝ E) (b : Basis I ℝ E) : ℝ :=
  Real.sqrt |(toMatrix b g).det|

lemma vol_reindex (g : BilinForm ℝ E) (b : Basis I ℝ E) (e : I ≃ J) :
    vol g (b.reindex e) = vol g b := by
  unfold vol
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 3
  ext
  simp [toMatrix_apply]

lemma vol_eq (g : BilinForm ℝ E) (b c : Basis I ℝ E) :
    vol g c = vol g b * |b.det c| := by
  unfold vol
  rw [← toMatrix_mul_basis_toMatrix b c, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Basis.det_apply]
  rw [mul_comm _ (toMatrix b g).det, mul_assoc, ← pow_two, abs_mul, abs_pow,
    Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq (abs_nonneg _)]

end

lemma vol_pi {I : Type} [Fintype I] [DecidableEq I] {J E : I → Type}
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (g : ∀ i, BilinForm ℝ (E i)) (b : ∀ i, Basis (J i) ℝ (E i)) :
    vol (piForm g) (Pi.basis b) = ∏ i, vol (g i) (b i) := by
  unfold vol
  rw [det_piForm, Finset.abs_prod, Real.sqrt_prod]
  exact fun _ _ => abs_nonneg _

lemma vol_ref {E : Type} [AddCommGroup E] [Module ℝ E]
    (g : BilinForm ℝ E) (b : Basis (Index K d) ℝ E)
    (h : ∀ i j, g (b i) (b j) =
      (traceDot ℚ K d (refBasis K d i) (refBasis K d j) : ℝ)) :
    vol g b = (Real.sqrt |(discr K : ℝ)|)^d := by
  have key : (toMatrix b g).det =
      algebraMap ℚ ℝ (toMatrix (refBasis K d) (traceDot ℚ K d)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [toMatrix_apply, h, RingHom.mapMatrix_apply, Matrix.map_apply, toMatrix_apply]
    rfl
  rw [vol, key, ref_det, map_pow, map_intCast, abs_pow]
  rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt _ ^ d from pow_nonneg (Real.sqrt_nonneg _) _),
      pow_right_comm, Real.sq_sqrt (abs_nonneg _)]

end Volume

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
