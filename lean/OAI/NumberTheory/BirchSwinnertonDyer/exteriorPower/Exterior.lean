module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Trace on exterior powers

Bridge between two Mathlib descriptions of minors: matrices in the exterior basis,
and coefficients of characteristic polynomials. Applies over commutative rings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.exteriorPower
open _root_.exteriorPower

open Module Set Matrix Polynomial

section Minors

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

/-- Coordinates in the exterior power basis are the minors. -/
theorem toMatrix_map_apply [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
    (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N) (n : ℕ)
    (s : powersetCard κ n) (t : powersetCard ι n) :
    LinearMap.toMatrix (b.exteriorPower n) (c.exteriorPower n) (map n f) s t =
      ((LinearMap.toMatrix b c f).submatrix
        (powersetCard.ofFinEmbEquiv.symm s) (powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [LinearMap.toMatrix_apply, basis_repr_apply, basis_apply, ιMulti_family,
    map_apply_ιMulti, ιMultiDual_apply_ιMulti, ← det_transpose]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply]

theorem trace_map_eq_sum_minors [d : DecidableEq ι] [Fintype ι]
    (b : Basis ι R M) (f : M →ₗ[R] M) (n : ℕ) :
    LinearMap.trace R _ (map n f) =
      ∑ s ∈ Finset.univ.powersetCard n,
        ((LinearMap.toMatrix b b f).submatrix
          (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
  classical
  let lo : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain rfl : d = lo.toDecidableEq := Subsingleton.elim _ _
  rw [LinearMap.trace_eq_matrix_trace R (b.exteriorPower n), Matrix.trace]
  refine Finset.sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
  · exact fun s _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro s _
    rw [diag_apply, toMatrix_map_apply, powersetCard.ofFinEmbEquiv_symm_apply]
    exact det_submatrix_equiv_self (s.val.orderIsoOfFin s.prop).toEquiv
      ((LinearMap.toMatrix b b f).submatrix
        (Subtype.val : s.val → ι) (Subtype.val : s.val → ι))

theorem trace_map_eq_coeff [DecidableEq ι] [Fintype ι]
    (b : Basis ι R M) (f : M →ₗ[R] M) (n : ℕ) :
    LinearMap.trace R _ (map n f) =
      (det (1 + (X : R[X]) • (LinearMap.toMatrix b b f).map C)).coeff n := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors]
  exact trace_map_eq_sum_minors b f n

variable [Module.Free R M] [Module.Finite R M] [Nontrivial R]

/-- The coefficients of the characteristic polynomial are the signed
traces of the exterior powers. -/
theorem charpoly_coeff_eq_trace (f : M →ₗ[R] M) (n : ℕ) (hn : n ≤ finrank R M) :
    f.charpoly.coeff (finrank R M - n) =
      (-1) ^ n * LinearMap.trace R _ (map n f) := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [finrank_eq_card_basis b] at hn ⊢
  rw [LinearMap.charpoly_def, charpoly_coeff_eq_sum_minors _ n hn,
    trace_map_eq_sum_minors b]

theorem trace_map_eq_zero (f : M →ₗ[R] M) (n : ℕ) (hn : finrank R M < n) :
    LinearMap.trace R _ (map n f) = 0 := by
  classical
  rw [trace_map_eq_sum_minors (Module.finBasis R M)]
  rw [Finset.powersetCard_eq_empty.mpr (by simpa), Finset.sum_empty]

end Minors

/-- Split version: elementary symmetric functions. -/
theorem trace_map_eq_esymm {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (f : M →ₗ[K] M) (hs : f.charpoly.Splits) (n : ℕ) :
    LinearMap.trace K _ (map n f) = f.charpoly.roots.esymm n := by
  rcases le_or_gt n (finrank K M) with h | h
  · apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ _)))
    rw [← charpoly_coeff_eq_trace f n h,
      coeff_eq_esymm_roots_of_splits hs (by rw [LinearMap.charpoly_natDegree]; omega),
      f.charpoly_monic.leadingCoeff, one_mul, f.charpoly_natDegree]
    rw [show finrank K M - (finrank K M - n) = n by omega]
  · have h' : f.charpoly.roots.card < n := by
      rw [← hs.natDegree_eq_card_roots, f.charpoly_natDegree]
      exact h
    rw [trace_map_eq_zero f n h, Multiset.esymm, Multiset.powersetCard_eq_empty _ h']
    simp

theorem map_smul_homogeneous {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (a : R) (f : M →ₗ[R] N) :
    map n (a • f) = a ^ n • map n f := by
  apply LinearMap.ext_on (ιMulti_span R n M)
  rintro _ ⟨m, rfl⟩
  rw [LinearMap.smul_apply, map_apply_ιMulti, map_apply_ιMulti]
  simpa [Function.comp_def] using (ιMulti R n).map_smul_univ (fun _ => a) (f ∘ m)

end OAI.NumberTheory.BirchSwinnertonDyer.exteriorPower
