module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Plane.Plane
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Power identity at plane order

From the plane rank hypothesis, produce polynomial operator
columns generating powers of every derivative **and of the
axial frequency**. This uses Nullstellensatz on the homogeneous
ideal after specialization, and Nakayama in sufficiently high
degree. We only need full rank off zero at *one reference*
specialization. Crucially, homogeneity lets us deduce a control
that costs one scalar determinant, nonzero at that reference.
Later the Weyl perturbation argument exploits the derivative
powers for finite-generation and uses the frequency power as
external parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open MvPolynomial

section

variable {s R : Type} [CommRing R]

/-- Nakayama in a quotient. -/
lemma annihilate_mod {M : Type} [AddCommGroup M] [Module R M]
    (I : Ideal R) (N P : Submodule R M) (hN : N.FG)
    (h : ∀ x ∈ N, ∃ y ∈ P, x - y ∈ I • N) :
    ∃ r, r - 1 ∈ I ∧ ∀ x ∈ N, r • x ∈ P := by
  have hq : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h x hx
    have : P.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    exact ⟨x-y, hxy, by rw [map_sub, this, sub_zero]⟩
  obtain ⟨r, hr, ha⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (hN.map _) hq
  refine ⟨r, hr, fun x hx => ?_⟩
  have : P.mkQ (r • x) = 0 := by
    rw [_root_.map_smul]
    exact ha _ ⟨_, hx, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp this

/-- Kernel reduction survives homogeneous projection. -/
lemma comp_ker_mem (h : R →+* ℂ) (p : MvPolynomial s R) (hp : map h p = 0)
    (m : ℕ) :
    homogeneousComponent m p ∈ RingHom.ker h • homogeneousSubmodule s R m := by
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro v _

  have ha : p.coeff v ∈ RingHom.ker h := by
    change h _ = 0
    rw [← coeff_map, hp]
    simp
  have e : monomial v (p.coeff v) = p.coeff v • monomial v (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, _root_.map_smul]
  exact Submodule.smul_mem_smul ha (homogeneousComponent_mem _ _)

/-- Homogeneous elements belong to the corresponding power of the
irrelevant ideal. -/
lemma homog_mem_pow (m : ℕ) :
    let J : Ideal (MvPolynomial s R) := Ideal.span (Set.range X)
    homogeneousSubmodule s R m ≤ (J ^ m).restrictScalars R := by
  intro J
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X]
  have h : Submodule.span R (Set.range X) ≤ J.restrictScalars R :=
    Submodule.span_le.mpr Ideal.subset_span
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    intro p _
    rw [Ideal.one_eq_top]
    change p ∈ (⊤ : Ideal (MvPolynomial s R))
    exact Submodule.mem_top
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact Submodule.mul_le.mpr fun _ hp _ hq => Ideal.mul_mem_mul (ih hp) (h hq)

variable [Finite s]

lemma null_power (I : Ideal (MvPolynomial s ℂ))
    (h : ∀ ξ ∈ zeroLocus ℂ I, ξ = 0) :
    ∃ m, homogeneousSubmodule s ℂ m ≤ I.restrictScalars ℂ := by
  let J : Ideal (MvPolynomial s ℂ) := Ideal.span (Set.range X)
  have hj : J ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro ξ hξ
    rw [h ξ hξ, aeval_X]
    rfl
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hj
    (Submodule.fg_span (Set.finite_range _))
  exact ⟨m, fun _ hp => hm (homog_mem_pow m hp)⟩

/-- Uniform localization cost from a homogeneous supply after
specialization. -/
lemma uniform_power (h : R →+* ℂ) (hs : Function.Surjective h)
    (S : Set (MvPolynomial s R)) (hom : ∀ p ∈ S, ∃ n, p.IsHomogeneous n)
    (hit : ∀ ξ : s → ℂ, ξ ≠ 0 → ∃ p ∈ S, eval₂Hom h ξ p ≠ 0) :
    ∃ (m : ℕ) (e : R), h e = 1 ∧ ∀ j, C e * X j ^ m ∈ Ideal.span S := by
  let I := Ideal.span S
  have hm : ∀ ξ ∈ zeroLocus ℂ (Ideal.map (map h) I), ξ = 0 := by
    intro ξ hξ
    by_contra hne
    obtain ⟨p, hp, hp'⟩ := hit ξ hne
    have H : aeval ξ (map h p) = 0 :=
      mem_zeroLocus_iff.mp hξ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span hp))
    apply hp'
    exact (eval_map _ _ _).symm.trans H
  obtain ⟨m, hm⟩ := null_power _ hm
  have reduce : ∀ x ∈ homogeneousSubmodule s R m, ∃ y ∈ I.restrictScalars R,
      x - y ∈ RingHom.ker h • homogeneousSubmodule s R m := by
    intro x hx
    have hm' : map h x ∈ Ideal.map (map h) I :=
      hm (IsHomogeneous.map hx h)
    obtain ⟨z, hz, hz'⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective h hs)).mp hm'
    have hz0 : map h (x - z) = 0 := by rw [map_sub, hz', sub_self]
    refine ⟨homogeneousComponent m z, ?_, ?_⟩

    · let := MvPolynomial.gradedAlgebra (σ := s) (R := R)
      exact homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ hom) hz m
    · simpa only [map_sub, homogeneousComponent_of_mem hx, ite_eq_left] using comp_ker_mem _ _ hz0 m
  obtain ⟨e, he, kill⟩ := annihilate_mod _ _ _ (homogeneousSubmodule_fg _ _ _) reduce
  change h (e - 1) = 0 at he
  rw [map_sub, map_one, sub_eq_zero] at he
  refine ⟨m, e, he, fun j => ?_⟩
  have : e • X j ^ m ∈ I := kill _ (isHomogeneous_X_pow _ _)
  rwa [Algebra.smul_def] at this

end

variable {Row Col s R : Type} [DecidableEq Row] [Fintype Row] [Fintype Col] [CommRing R]

/-- Scalars paid as diagonal by a matrix over a commutative ring. -/
def paid (A : Matrix Row Col R) : Ideal R where
  carrier := {p | ∃ B : Matrix Col Row R, A * B = p • 1}
  add_mem' := by
    rintro p q ⟨B, hB⟩ ⟨D, hD⟩
    exact ⟨B+D, by rw [Matrix.mul_add, hB, hD, add_smul]⟩
  zero_mem' := ⟨0, by rw [Matrix.mul_zero, zero_smul]⟩
  smul_mem' := by
    rintro r p ⟨B, hB⟩
    exact ⟨r • B, by rw [Matrix.mul_smul, hB, smul_eq_mul, mul_smul]⟩

lemma det_homog (A : Matrix Row Row (MvPolynomial s R)) (r : Row → ℕ)
    (h : ∀ i j, (A i j).IsHomogeneous (r i)) :
    A.det.IsHomogeneous (∑ i, r i) := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have hp := IsHomogeneous.prod Finset.univ (fun i => A (σ i) i)
    (fun i => r (σ i)) (fun i _ => h _ _)
  rw [Equiv.sum_comp σ] at hp
  let z : R := (σ.sign : ℤ)
  have hs := (isHomogeneous_C (σ := s) z).mul hp
  simpa only [z, map_intCast, zero_add] using hs

variable [Algebra ℂ R]
  {h : R →ₐ[ℂ] ℂ} {A : Matrix Row Col (MvPolynomial s R)}

lemma hit (hA : Plane h A) (ξ : s → ℂ) (hne : ξ ≠ 0) :
    ∃ p ∈ paid A, (∃ n, p.IsHomogeneous n) ∧ eval₂Hom h.toRingHom ξ p ≠ 0 := by
  obtain ⟨r, c, hc⟩ := hA.graded
  obtain ⟨k, hk⟩ : ∃ k, ξ k ≠ 0 := by
    by_contra! hn
    exact hne (funext hn)
  let e := eval₂Hom h.toRingHom ξ
  choose b hb using fun j : Row =>
    hA.rank _ hne (fun i => (1 : Matrix Row Row ℂ) i j)
  let z (i : Col) (j : Row) := algebraMap ℂ R (b j i / (ξ k ^ c i))
  let B : Matrix Col Row (MvPolynomial s R) :=
    Matrix.of fun i j => X k ^ c i * C (z i j)
  refine ⟨(A * B).det, ⟨B * (A*B).adjugate, ?_⟩, ⟨_, det_homog _ r ?_⟩, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_adjugate]
  · intro i j
    rw [Matrix.mul_apply]
    apply IsHomogeneous.sum
    intro l _
    simpa only [B, Matrix.of_apply, ← mul_assoc, add_zero] using
      (hc i l k).mul (isHomogeneous_C s (z l j))
  have hb' : ∀ i j, B.map e i j = b j i := by
    intro i j
    simp only [B, Matrix.map_apply, Matrix.of_apply, e, map_mul, map_pow,
      eval₂Hom_X', eval₂Hom_C, z, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self_apply]
    exact mul_div_cancel₀ _ (pow_ne_zero _ hk)

  have he : e.mapMatrix (A * B) = 1 := by
    ext i j
    change e ((A * B) i j) = _
    rw [e.map_matrix_mul, Matrix.mul_apply]
    simp only [hb']
    exact congrFun (hb j) i
  exact (e.map_det _).trans_ne (by rw [he, Matrix.det_one]; exact one_ne_zero)

public theorem powers [Finite s] (hA : Plane h A) :
    ∃ (m : ℕ) (e : R), h e = 1 ∧ ∀ j : s, ∃ B : Matrix Col Row (MvPolynomial s R),
      A * B = (C e * X j ^ m) • (1 : Matrix Row Row (MvPolynomial s R)) := by
  let S := {p ∈ paid A | ∃ n, p.IsHomogeneous n}
  have hs : Function.Surjective h.toRingHom :=
    fun z => ⟨algebraMap ℂ R z, h.commutes _⟩
  have hp : Ideal.span S ≤ paid A := Ideal.span_le.mpr fun _ hp => hp.1
  obtain ⟨m, e, he, h⟩ := uniform_power h.toRingHom hs S (fun _ hp => hp.2) fun ξ hne => by
    obtain ⟨p, hp, hh, hn⟩ := hA.hit ξ hne
    exact ⟨p, ⟨hp, hh⟩, hn⟩
  exact ⟨m, e, he, fun j => hp (h j)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Plane
