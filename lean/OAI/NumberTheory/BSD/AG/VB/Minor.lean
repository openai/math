module
public import OAI.NumberTheory.BSD.AG.VB.Split
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Splittings via unit minors

Over a local ring, split injectivity / surjectivity is equivalent to
some full-size minor being a unit. These properties are both preserved
and reflected on extension by a local map.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.AG
open Module

variable {R S : Type*} [CommRing R] [CommRing S]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
theorem unit_row_minor_iff [IsLocalRing R] (M : Matrix m n R) :
    (∃ i : n → m, IsUnit (M.submatrix i id).det) ↔
    (∃ N : Matrix n m R, N * M = 1) := by
  constructor
  · rintro ⟨i, hi⟩
    classical
    let S := (1 : Matrix m m R).submatrix i id
    have hS : S * M = M.submatrix i id := by
      simpa using (Matrix.submatrix_mul 1 M i id id Function.bijective_id).symm
    exact ⟨(M.submatrix i id)⁻¹ * S, by rw [Matrix.mul_assoc, hS, Matrix.nonsing_inv_mul _ hi]⟩
  · rintro ⟨N, hN⟩
    let f := (Matrix.detRowAlternating (n := n) (R := R)).toMultilinearMap
    have he : (fun i => ∑ j, N i j • M j) = (fun i => (N * M) i) := by
      funext i k
      rw [Finset.sum_apply]
      rfl
    have h : IsUnit (f (fun i => ∑ j, N i j • M j)) := by
      rw [he, hN]
      exact show IsUnit (1 : Matrix n n R).det by simp
    rw [f.map_sum] at h
    obtain ⟨k, -, hk⟩ := IsLocalRing.exists_of_isUnit_sum h
    rw [f.map_smul_univ (fun i => N i (k i)) (fun i => M (k i)),
      smul_eq_mul, IsUnit.mul_iff] at hk
    exact ⟨k, hk.2⟩

omit [DecidableEq n] in
theorem unit_col_minor_iff [IsLocalRing R] (M : Matrix m n R) :
    (∃ i : m → n, IsUnit (M.submatrix id i).det) ↔
    (∃ N : Matrix n m R, M * N = 1) := by
  have h := unit_row_minor_iff M.transpose
  simp only [← Matrix.transpose_submatrix, Matrix.det_transpose] at h
  rw [h]
  constructor <;> rintro ⟨N, hN⟩ <;> exact ⟨N.transpose, by
    simpa using congrArg Matrix.transpose hN⟩

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
  [IsLocalRing R]
  (f : A →ₗ[R] B) (a : Basis n R A) (b : Basis m R B)

omit [DecidableEq m] in
theorem splitInj_iff_minor :
    SplitInj f ↔ ∃ i : n → m, IsUnit ((LinearMap.toMatrix a b f).submatrix i id).det := by
  classical
  rw [unit_row_minor_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨LinearMap.toMatrix b a r, by rw [← LinearMap.toMatrix_comp, hr, LinearMap.toMatrix_id]⟩
  · rintro ⟨N, hN⟩
    obtain ⟨r, rfl⟩ := (LinearMap.toMatrix b a).surjective N
    exact ⟨r, (LinearMap.toMatrix a a).injective (by rw [LinearMap.toMatrix_comp _ b,
      hN, LinearMap.toMatrix_id])⟩

theorem splitSurj_iff_minor :
    SplitSurj f ↔ ∃ i : m → n, IsUnit ((LinearMap.toMatrix a b f).submatrix id i).det := by
  rw [unit_col_minor_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨LinearMap.toMatrix b a s, by rw [← LinearMap.toMatrix_comp, hs, LinearMap.toMatrix_id]⟩
  · rintro ⟨N, hN⟩
    obtain ⟨s, rfl⟩ := (LinearMap.toMatrix b a).surjective N
    exact ⟨s, (LinearMap.toMatrix b b).injective (by rw [LinearMap.toMatrix_comp _ a,
      hN, LinearMap.toMatrix_id])⟩

variable {f a b}
  {A' B' : Type*} [AddCommGroup A'] [AddCommGroup B'] [Module S A'] [Module S B']
  [IsLocalRing S]
  {g : A' →ₗ[S] B'} {a' : Basis n S A'} {b' : Basis m S B'}
  {i : R →+* S} (hi : ∀ x, IsUnit x ↔ IsUnit (i x))
  (h : LinearMap.toMatrix a' b' g = (LinearMap.toMatrix a b f).map i)
include hi h

omit [DecidableEq m] in
theorem splitInj_iff_minor_map : SplitInj f ↔ SplitInj g := by
  rw [splitInj_iff_minor f a b, splitInj_iff_minor g a' b', h]
  refine exists_congr fun k => ?_
  rw [hi, i.map_det]
  rfl

theorem splitSurj_iff_minor_map : SplitSurj f ↔ SplitSurj g := by
  rw [splitSurj_iff_minor f a b, splitSurj_iff_minor g a' b', h]
  refine exists_congr fun k => ?_
  rw [hi, i.map_det]
  rfl

end OAI.NumberTheory.BSD.AG
