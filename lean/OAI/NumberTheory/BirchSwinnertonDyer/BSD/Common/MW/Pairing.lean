module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MWBasis
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Pairings on Mordell–Weil lattices

Generic algebra for regulators and height pairings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open Module
open scoped TensorProduct

namespace MW

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Absolute determinant of a pairing at any pair of equally sized finite Mordell–Weil bases
(assuming bilinearity; sup convention returns 0 if there are no such bases). -/
def regulator (h : M → N → ℝ) : ℝ :=
  sSup {x | ∃ (P : Fin (finrank ℤ M) → M) (Q : Fin (finrank ℤ M) → N),
    IsMWBasis P ∧ IsMWBasis Q ∧ x = |(Matrix.of fun i j => h (P i) (Q j)).det|}

section extend

variable (S : Type*) [CommRing S] [Algebra ℝ S]

/-- Extend a bi-additive real pairing over any real algebra. -/
def extend (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ) :
    S ⊗[ℤ] M →ₗ[S] S ⊗[ℤ] N →ₗ[S] S :=
  (((LinearMap.liftBaseChangeEquiv S).toLinearMap.restrictScalars ℤ) ∘ₗ
    h.compr₂ (algebraMap ℝ S).toIntAlgHom.toLinearMap).liftBaseChange S

theorem extend_tmul_tmul (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ) (s t : S) (x : M) (y : N) :
    extend S h (s ⊗ₜ x) (t ⊗ₜ y) = s * (t * algebraMap ℝ S (h x y)) :=
  rfl

end extend

section regulator

attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

theorem transition_baseChange (S : Type*) [CommRing S] [Algebra ℚ S]
    {P P' : ι → M} (hP : IsMWBasis P) (hP' : IsMWBasis P') :
    (hP.baseChange S).toMatrix (hP'.baseChange S) =
      ((hP.basis.toMatrix hP'.basis).map (algebraMap ℤ S)) := by
  ext i j
  rw [Basis.toMatrix_apply, hP'.baseChange_apply S, IsMWBasis.baseChange, Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, baseChangeQuotientTorsionEquiv_tmul,
    Basis.baseChange_repr_tmul, Matrix.map_apply, Basis.toMatrix_apply, hP'.basis_apply,
    Algebra.algebraMap_eq_smul_one]

variable [Fintype ι] [DecidableEq ι] {P P' : ι → M} {Q Q' : ι → N}

private theorem abs_det_transition (hP : IsMWBasis P) (hP' : IsMWBasis P') :
    |((hP.baseChange ℝ).toMatrix (hP'.baseChange ℝ)).det| = 1 := by
  rw [transition_baseChange]
  change |((algebraMap ℤ ℝ).mapMatrix _).det| = 1
  rw [← RingHom.map_det, ← Basis.det_apply]
  rcases Int.isUnit_iff.mp (hP.basis.isUnit_det hP'.basis) with h | h <;> simp [h]

theorem extend_matrix (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ) (S : Type*) [CommRing S] [Algebra ℝ S]
    [Algebra ℚ S] (hP : IsMWBasis P) (hQ : IsMWBasis Q) :
    LinearMap.toMatrix₂ (hP.baseChange S) (hQ.baseChange S) (extend S h) =
      (algebraMap ℝ S).mapMatrix (Matrix.of fun i j => h (P i) (Q j)) := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, hP.baseChange_apply S, hQ.baseChange_apply S,
    extend_tmul_tmul, one_mul, one_mul]
  rfl

private theorem extend_matrix_real (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ)
    (hP : IsMWBasis P) (hQ : IsMWBasis Q) :
    LinearMap.toMatrix₂ (hP.baseChange ℝ) (hQ.baseChange ℝ) (extend ℝ h) =
      Matrix.of fun i j => h (P i) (Q j) :=
  extend_matrix h ℝ hP hQ

private theorem det_eq (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ)
    (hP : IsMWBasis P) (hQ : IsMWBasis Q) (hP' : IsMWBasis P') (hQ' : IsMWBasis Q') :
    |(Matrix.of fun i j => h (P i) (Q j)).det| =
      |(Matrix.of fun i j => h (P' i) (Q' j)).det| := by
  rw [← extend_matrix_real h hP hQ,
    ← LinearMap.toMatrix₂_mul_basis_toMatrix (hP'.baseChange ℝ) (hQ'.baseChange ℝ)]
  simp [abs_mul, abs_det_transition, extend_matrix_real]

theorem regulator_eq (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ) (hP : IsMWBasis P) (hQ : IsMWBasis Q) :
    regulator (fun x y => h x y) = |(Matrix.of fun i j => h (P i) (Q j)).det| := by
  let e : Fin (finrank ℤ M) ≃ ι :=
    (Fintype.equivFinOfCardEq (by rw [hP.finrank_eq, Nat.card_eq_fintype_card])).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  let hP' := hP.comp_equiv e
  let hQ' := hQ.comp_equiv e
  unfold regulator
  refine (congrArg sSup ?_).trans (csSup_singleton _)
  ext
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact det_eq h hp hq hP' hQ'
  · intro he
    exact ⟨_, _, hP', hQ', he⟩

end regulator

section perfect

variable [Fintype ι] [DecidableEq ι]

/-- Perfect pairing iff its square matrix has unit determinant. -/
theorem perfect_iff_isUnit_det {S : Type*} [CommRing S] [Module S M] [Module S N]
    (b : Basis ι S M) (c : Basis ι S N) (p : M →ₗ[S] N →ₗ[S] S) :
    p.IsPerfPair ↔ IsUnit (LinearMap.toMatrix₂ b c p).det := by
  have hM : LinearMap.toMatrix₂ b c p = (LinearMap.toMatrix b c.dualBasis p).transpose := by
    ext
    rw [LinearMap.toMatrix₂_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      Basis.dualBasis_repr]
  rw [hM, Matrix.det_transpose]
  constructor
  · intro hp
    exact (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).isUnit_det
      b c.dualBasis
  · intro hd
    have := Free.of_basis c
    have := Module.Finite.of_basis c
    apply LinearMap.IsPerfPair.of_bijective
    rw [← LinearEquiv.coe_ofIsUnitDet hd]
    exact LinearEquiv.bijective _

theorem regulator_pos_iff {P : ι → M} {Q : ι → N} (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ)
    (hP : IsMWBasis P) (hQ : IsMWBasis Q) :
    0 < regulator (fun x y => h x y) ↔ (extend ℝ h).IsPerfPair := by
  rw [perfect_iff_isUnit_det (hP.baseChange ℝ) (hQ.baseChange ℝ),
    extend_matrix_real, isUnit_iff_ne_zero, regulator_eq h hP hQ, abs_pos]

theorem perfect_extend {P : ι → M} {Q : ι → N} (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ)
    (S : Type*) [CommRing S] [Algebra ℝ S] (hP : IsMWBasis P) (hQ : IsMWBasis Q)
    (hh : (extend ℝ h).IsPerfPair) :
    (extend S h).IsPerfPair := by
  let : Algebra ℚ S := ((algebraMap ℝ S).comp (algebraMap ℚ ℝ)).toAlgebra
  rw [perfect_iff_isUnit_det (hP.baseChange S) (hQ.baseChange S), extend_matrix, ← RingHom.map_det]
  rw [perfect_iff_isUnit_det (hP.baseChange ℝ) (hQ.baseChange ℝ), extend_matrix_real] at hh
  exact hh.map _

end perfect

section rounding


private theorem round (x a : ℝ) :
    ∃ n : ℤ, |(n : ℝ) - x| ≤ 1 ∧ ((n : ℝ) - x) * a ≤ 0 := by
  rcases le_total 0 a with ha | ha
  · refine ⟨⌊x⌋, ?_, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Int.floor_le x)) ha⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.floor_le x))]
    linarith only [Int.lt_floor_add_one x]
  · refine ⟨⌈x⌉, ?_, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Int.le_ceil x)) ha⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.le_ceil x))]
    linarith only [Int.ceil_lt_add_one x]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
  (q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Basis ι ℝ V)

private theorem cube_bound (u : V) (hu : ∀ i, |b.repr u i| ≤ 1) :
    q u u ≤ ∑ i, ∑ j, |q (b i) (b j)| := by
  rw [← b.sum_repr u, LinearMap.map_sum₂]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ 1 * (1 * |q (b i) (b j)|) := by gcongr <;> exact hu _
    _ = _ := by rw [one_mul, one_mul]

private theorem cross_nonpos (v u : V)
    (hu : ∀ i, b.repr u i * (q v (b i) + q (b i) v) ≤ 0) :
    q v u + q u v ≤ 0 := by
  rw [← b.sum_repr u, LinearMap.map_sum₂, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
  exact hu i

private theorem round_vector (t : M →+ V) (ht : ∀ i, ∃ m, t m = b i) (v : V) :
    ∃ m, (∀ i, |b.repr (t m) i - b.repr v i| ≤ 1) ∧
      q (t m) (t m) ≤ q v v + ∑ i, ∑ j, |q (b i) (b j)| := by
  choose n hsmall hcross using fun i => round (b.repr v i) (q v (b i) + q (b i) v)
  choose p hp using ht
  let m := ∑ i, n i • p i
  have hm (i) : b.repr (t m) i = n i := by
    have : t m = ∑ j, (n j : ℝ) • b j := by
      simp only [m, map_sum, map_zsmul, hp, Int.cast_smul_eq_zsmul]
    rw [this]
    exact congrFun (b.repr_sum_self fun j => (n j : ℝ)) i
  let u := t m - v
  have hu (i) : b.repr u i = n i - b.repr v i := by
    rw [show u = t m - v from rfl, map_sub, Finsupp.sub_apply, hm]
  refine ⟨m, fun i => hm i ▸ hsmall i, ?_⟩
  rw [show t m = v + u by dsimp [u]; abel, map_add q, LinearMap.add_apply, map_add, map_add]
  have h1 := cube_bound q b u (fun i => by rw [hu]; exact hsmall i)
  have h2 := cross_nonpos q b v u (fun i => by rw [hu]; exact hcross i)
  linarith only [h1, h2]

/-- Positive definiteness from Northcott finiteness on a full lattice. -/
theorem pos_of_finite (t : M →+ V) (ht : ∀ i, ∃ m, t m = b i)
    (hf : ∀ c, {m | q (t m) (t m) ≤ c}.Finite) {v : V} (hv : v ≠ 0) :
    0 < q v v := by
  by_contra! hv'
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ((map_ne_zero_iff b.repr b.repr.injective).mpr hv)
  change b.repr v i ≠ 0 at hi
  let c := ∑ i, ∑ j, |q (b i) (b j)|
  obtain ⟨d, hd⟩ := ((hf c).image (fun m => b.repr (t m) i)).bddAbove
  let r := (d + 2) / b.repr v i
  have hw : q (r • v) (r • v) ≤ 0 := by
    rw [map_smul q, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hv'
  obtain ⟨m, hm, hmq⟩ := round_vector q b t ht (r • v)
  have hm' : b.repr (t m) i ≤ d :=
    hd ⟨m, hmq.trans ((add_le_add_left hw _).trans (zero_add c).le), rfl⟩
  have hap := (abs_le.mp (hm i)).1
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi] at hap
  linarith only [hap, hm']

end rounding

section polar

variable [Module.Finite ℤ M]
  (h : M →ₗ[ℤ] N →ₗ[ℤ] ℝ) (f : M →ₗ[ℤ] N)

theorem polar_pos (hf : ∀ c, {m | h m (f m) ≤ c}.Finite)
    {v : ℝ ⊗[ℤ] M} (hv : v ≠ 0) :
    0 < extend ℝ h v (f.baseChange ℝ v) := by
  obtain ⟨P, hP⟩ := exists_isMWBasis M
  let q := (extend ℝ h).compl₂ (f.baseChange ℝ)
  let t := (TensorProduct.mk ℤ ℝ M 1).toAddMonoidHom
  refine pos_of_finite q (hP.baseChange ℝ) t (fun i => ⟨P i, (hP.baseChange_apply ℝ i).symm⟩) ?_ hv
  intro c
  refine (hf c).subset fun m hm => ?_
  change q (1 ⊗ₜ m) (1 ⊗ₜ m) ≤ c at hm
  change h m (f m) ≤ c
  simpa only [q, LinearMap.compl₂_apply, LinearMap.baseChange_tmul, extend_tmul_tmul,
    one_mul, Algebra.algebraMap_self, RingHom.id_apply] using hm

theorem perfect_of_polar [Module.Finite ℤ N]
    (hf : ∀ c, {m | h m (f m) ≤ c}.Finite)
    (hr : finrank ℤ M = finrank ℤ N) (S : Type*) [CommRing S] [Algebra ℝ S] :
    (extend S h).IsPerfPair := by
  obtain ⟨P, hP⟩ := exists_isMWBasis M
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin (finrank ℤ M) → N, IsMWBasis Q := by
    rw [hr]
    exact exists_isMWBasis N
  apply perfect_extend h S hP hQ
  apply LinearMap.IsPerfPair.of_bijective
  have hi : Function.Injective (extend ℝ h) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v e
    by_contra hv
    have := polar_pos h f hf hv
    rw [e, LinearMap.zero_apply] at this
    exact lt_irrefl _ this
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  change _ = finrank ℝ (Dual ℝ _)
  rw [Subspace.dual_finrank_eq, finrank_baseChange_int, finrank_baseChange_int]
  exact hr

end polar

end MW

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
