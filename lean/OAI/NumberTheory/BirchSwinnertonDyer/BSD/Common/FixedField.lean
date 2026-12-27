module
-- Extracted from OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Fixed field lemmas
-/

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

section

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-- Extend an automorphism of a subring of an algebraically closed field. -/
public lemma extend_aut {R : Type*} [CommRing R] (i : R →+* Ω)
    (inj : Function.Injective i) (u : R ≃+* R) :
    ∃ σ : Ω ≃+* Ω, ∀ x, σ (i x) = i (u x) := by
  let := i.toAlgebra
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  obtain ⟨s, h⟩ := exists_isTranscendenceBasis R Ω
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → Ω))
  let e := h.1.aevalEquiv
  let v : A ≃+* A := e.toRingEquiv.symm.trans
    ((MvPolynomial.mapEquiv _ u).trans e.toRingEquiv)
  have k (x : R) : v (algebraMap R A x) = algebraMap R A (u x) := by
    change e (MvPolynomial.mapEquiv _ u (e.symm _)) = _
    rw [e.symm.commutes, MvPolynomial.mapEquiv_apply]
    change e (MvPolynomial.map _ (MvPolynomial.C x)) = _
    rw [MvPolynomial.map_C]
    exact e.commutes _
  have : IsAlgClosure A Ω := IsAlgClosed.isAlgClosure_of_transcendence_basis _ h
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω v, fun x ↦ ?_⟩
  change IsAlgClosure.equivOfEquiv Ω Ω v (algebraMap R Ω x) = algebraMap R Ω _
  rw [IsScalarTower.algebraMap_apply R A Ω, IsAlgClosure.equivOfEquiv_algebraMap, k]
  exact (IsScalarTower.algebraMap_apply ..).symm

open Polynomial in
/-- Fixed field in a perfect setting. -/
public lemma fixed_aut {K : Type*} [Field K] [PerfectField K] [Algebra K Ω] (x : Ω)
    (h : ∀ σ : Ω ≃+* Ω, (∀ a, σ (algebraMap K Ω a) = algebraMap K Ω a) → σ x = x) :
    ∃ c, algebraMap K Ω c = x := by
  have a : IsAlgebraic K x := by
    by_contra t
    let u := algEquivAevalXAddC (1 : K)
    obtain ⟨σ, e⟩ := extend_aut (aeval (R := K) x).toRingHom
      (transcendental_iff_injective.mp t) u.toRingEquiv
    change ∀ p, σ (aeval x p) = aeval x (u p) at e
    have k := h σ fun c ↦ by rw [← (aeval x).commutes c, e, u.commutes]
    simpa [u, k] using e X
  let B := algebraicClosure K Ω
  let y : B := ⟨x, mem_algebraicClosure_iff.mpr a⟩
  have w : ∀ σ : B ≃ₐ[K] B, σ y = y := fun σ ↦ by
    obtain ⟨τ, e⟩ := extend_aut (algebraMap B Ω) (algebraMap B Ω).injective σ.toRingEquiv
    change ∀ z, τ (algebraMap B Ω z) = algebraMap B Ω (σ z) at e
    apply (algebraMap B Ω).injective
    rw [← e]
    exact h τ fun c ↦ by rw [IsScalarTower.algebraMap_apply K B Ω, e, σ.commutes]

  obtain ⟨c, e⟩ := (InfiniteGalois.mem_bot_iff_fixed y).mpr w
  change algebraMap K B c = y at e
  exact ⟨c, by rw [IsScalarTower.algebraMap_apply K B Ω, e]; rfl⟩

end

public lemma mem_subfield (K : IntermediateField ℚ ℂ) (x : ℂ) :
    x ∈ K ↔ ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ x = x := by
  refine ⟨fun m _ h ↦ h x m, fun e ↦ ?_⟩
  obtain ⟨c, rfl⟩ := fixed_aut (K := K) x fun σ h ↦ e σ fun y m ↦ h ⟨y, m⟩
  exact c.property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
