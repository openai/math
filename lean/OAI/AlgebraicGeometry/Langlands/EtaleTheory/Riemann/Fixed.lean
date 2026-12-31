module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # Fixed field over a characteristic zero field -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

variable {K M R : Type} [Field K] [Field M] [Algebra K M] [IsAlgClosed M]

lemma aut_extend_ring [CommRing R] (f : R →+* M) (hi : Function.Injective f)
    (e : R ≃+* R) :
    ∃ g : M ≃+* M, ∀ x, g (f x) = f (e x) := by
  let := f.toAlgebra
  have : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective ..).mpr hi
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis R M
  let B := Algebra.adjoin R (Set.range (Subtype.val : s → M))
  have : IsAlgClosure B M := IsAlgClosed.isAlgClosure_of_transcendence_basis _ h
  let p : MvPolynomial s R ≃ₐ[R] B := h.1.aevalEquiv
  let q := MvPolynomial.mapEquiv s e
  let b := p.toRingEquiv.symm.trans (q.trans p.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv M M b,fun x => ?_⟩
  have qe : q (algebraMap R _ x) = algebraMap R _ (e x) := MvPolynomial.map_C ..
  have be : b (algebraMap R B x) = algebraMap R B (e x) := by
    change p (q (p.symm _)) = _
    rw [p.symm.commutes,qe,p.commutes]
  exact (IsAlgClosure.equivOfEquiv_algebraMap M M b (algebraMap R B x)).trans
    (congrArg (algebraMap B M) be)

lemma aut_extend [CommRing R] [Algebra K R] (f : R →ₐ[K] M)
    (hi : Function.Injective f) (e : R ≃ₐ[K] R) :
    ∃ g : Gal(M/K), ∀ x, g (f x) = f (e x) := by
  obtain ⟨g,c⟩ := aut_extend_ring f.toRingHom hi e.toRingEquiv
  change ∀ x, g (f x) = f (e x) at c
  have d (x) : g (algebraMap K M x) = algebraMap K M x := by
    rw [← f.commutes,c,e.commutes]
  exact ⟨{ g with commutes' := d },c⟩

open Polynomial in
lemma aut_add {x : M} (h : Transcendental K x) (t : K) :
    ∃ g : Gal(M/K), g x = x + algebraMap K M t := by
  obtain ⟨g,c⟩ := aut_extend (aeval x) (transcendental_iff_injective.mp h) (algEquivAevalXAddC t)
  exact ⟨g,by simpa using c X⟩

lemma fixed [CharZero K] {x : M} (h : ∀ g : Gal(M/K), g x = x) :
    x ∈ Set.range (algebraMap K M) := by
  have hx : IsAlgebraic K x := by
    by_contra t
    obtain ⟨g,c⟩ := aut_add t 1
    rw [h,map_one] at c
    simp at c
  let A := algebraicClosure K M
  let y : A := ⟨x,hx.isIntegral⟩
  have m := (InfiniteGalois.mem_bot_iff_fixed (k := K) y).mpr (fun e => by
    obtain ⟨g,c⟩ := aut_extend A.val A.val.injective e
    exact Subtype.ext ((c y).symm.trans (h g)))
  obtain ⟨a,c⟩ := m
  exact ⟨a,congrArg Subtype.val c⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann
