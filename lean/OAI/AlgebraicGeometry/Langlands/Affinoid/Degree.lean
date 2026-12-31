module

public import Mathlib.RingTheory.Flat.Rank

import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Artinian.Ring

/-!
# Degree of finite flat maps

Formulated for algebra maps, used in particular for maps of affinoids.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open scoped TensorProduct

section Ring

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

structure DegreeAlg (n : ℕ) : Prop where
  finite : Module.Finite A B
  flat : Module.Flat A B
  rank (p : PrimeSpectrum A) : Module.rankAtStalk B p = n

namespace DegreeAlg
variable {A B} {n m : ℕ}

lemma unique [Nontrivial A] (h : DegreeAlg A B n) (h' : DegreeAlg A B m) :
    n = m := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  rw [← h.rank p, ← h'.rank p]

lemma pos [Nontrivial B] (h : DegreeAlg A B n) : 0 < n := by
  have := h.finite
  have := h.flat
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
  rw [← h.rank (p.comap (algebraMap A B))]
  rw [PrimeSpectrum.rankAtStalk_pos_iff_mem_range_comap]
  exact ⟨p,rfl⟩

lemma injective (h : DegreeAlg A B n) (hn : 0 < n) :
    Function.Injective (algebraMap A B) := by
  have := h.finite
  have := h.flat
  exact Module.rankAtStalk_pos_iff_algebraMap_injective.mp fun p => h.rank p ▸ hn

lemma finrank [Nontrivial A] [Module.Free A B] (h : DegreeAlg A B n) :
    Module.finrank A B = n := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  simpa only [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] using h.rank p

variable (C : Type*) [CommRing C]

lemma of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι A B) :
    DegreeAlg A B (Nat.card ι) := by
  have : Module.Free A B := Module.Free.of_basis b
  refine ⟨Module.Finite.of_basis b, inferInstance, fun p => ?_⟩
  have : Nontrivial A := ⟨0,1,fun he => p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr (he ▸ p.asIdeal.zero_mem))⟩
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]
  exact Module.finrank_eq_nat_card_basis b

lemma baseChange [Algebra A C] (h : DegreeAlg A B n) :
    DegreeAlg C (C ⊗[A] B) n := by
  have := h.finite
  have := h.flat
  exact ⟨inferInstance, inferInstance, fun p => by rw [Module.rankAtStalk_baseChange,h.rank]⟩

lemma basis [Finite (MaximalSpectrum A)] (h : DegreeAlg A B n) :
    Nonempty (Module.Basis (Fin n) A B) := by
  have := h.finite
  have := h.flat
  refine Module.nonempty_basis_of_flat_of_finrank_eq _ _ _ fun p => ?_
  let := Ideal.Quotient.field p.asIdeal
  exact (h.baseChange _).finrank

lemma finrank_of_finite (k : Type*) [Field k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    [Module.Finite k A] (h : DegreeAlg A B n) :
    Module.finrank k B = Module.finrank k A * n := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨b⟩ := h.basis
  rw [((b.equivFun.restrictScalars k).finrank_eq), Module.finrank_pi_fintype]
  simp [mul_comm]

variable {C}

lemma trans [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (h : DegreeAlg A B n) (k : DegreeAlg B C m) :
    DegreeAlg A C (n*m) := by
  have := h.finite
  have := h.flat
  have := k.finite
  have := k.flat
  have : Module.Finite A C := .trans B _
  have : Module.Flat A C := .trans A B C
  refine ⟨inferInstance,inferInstance,fun p => ?_⟩
  rw [Module.rankAtStalk_eq]
  let κ := p.asIdeal.ResidueField
  change Module.finrank κ (κ ⊗[A] C) = _
  let : Algebra B (κ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  rw [← (Algebra.IsPushout.cancelBaseChange A κ B (κ ⊗[A] B) C).finrank_eq]
  rw [(k.baseChange _).finrank_of_finite κ,(h.baseChange κ).finrank]


lemma equiv [Algebra A C] (h : DegreeAlg A B n) (e : B ≃ₗ[A] C) :
    DegreeAlg A C n := by
  have := h.finite
  have := h.flat
  exact ⟨Module.Finite.equiv e, Module.Flat.of_linearEquiv e.symm,
    fun p => by rw [← Module.rankAtStalk_eq_of_equiv e,h.rank]⟩

lemma bijective (hf : Function.Bijective (algebraMap A B)) :
    DegreeAlg A B 1 := by
  let e := AlgEquiv.ofBijective (Algebra.ofId A B) hf
  have : DegreeAlg A A 1 := by simpa using of_basis (Module.Basis.singleton Unit A)
  exact this.equiv e.toLinearEquiv

lemma exists_of_domain [IsDomain A] [Module.Finite A B] [Module.Flat A B] :
    ∃ n, DegreeAlg A B n := by
  exact ⟨_,inferInstance,inferInstance, fun p =>
    (Module.rankAtStalk_eq_of_le_of_finite_of_flat B (bot_le (a := p))).symm⟩

end DegreeAlg

end Ring

section

variable {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]
  {f : A →ₐ[K] B} {g : B →ₐ[K] C} {n m : ℕ}

@[expose] def Degree (f : A →ₐ[K] B) (n : ℕ) : Prop :=
  letI := f.toAlgebra; DegreeAlg A B n

lemma degree_toAlgHom [Algebra A B] [IsScalarTower K A B] :
    Degree (IsScalarTower.toAlgHom K A B) n ↔ DegreeAlg A B n := by
  change (letI := (algebraMap A B).toAlgebra; DegreeAlg A B n) ↔ _
  rw [toAlgebra_algebraMap]

namespace Degree

lemma finite (h : Degree f n) : f.Finite :=
  letI := f.toAlgebra
  DegreeAlg.finite h

lemma flat (h : Degree f n) : f.toRingHom.Flat :=
  letI := f.toAlgebra
  DegreeAlg.flat h

lemma pos [Nontrivial B] (h : Degree f n) : 0 < n :=
  letI := f.toAlgebra
  DegreeAlg.pos h

lemma injective (h : Degree f n) (hn : 0 < n) : Function.Injective f :=
  letI := f.toAlgebra
  DegreeAlg.injective h hn

lemma unique [Nontrivial A] (h : Degree f n) (k : Degree f m) : n = m :=
  letI := f.toAlgebra
  DegreeAlg.unique h k

lemma trans (h : Degree f n) (k : Degree g m) : Degree (g.comp f) (n*m) :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (g.comp f).toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq fun _ => rfl
  DegreeAlg.trans h k

lemma bijective (h : Function.Bijective f) : Degree f 1 :=
  letI := f.toAlgebra
  DegreeAlg.bijective h

lemma post (h : Degree f n) (hg : Function.Bijective g) : Degree (g.comp f) n := by
  simpa using h.trans (.bijective hg)

lemma pre (h : Degree g m) (hf : Function.Bijective f) : Degree (g.comp f) m := by
  simpa using (bijective hf).trans h

lemma exists_of_domain [IsDomain A] (hf : f.Finite) (h : f.toRingHom.Flat) :
    ∃ n, Degree f n :=
  letI := f.toAlgebra
  have : Module.Finite A B := hf
  have : Module.Flat A B := h
  DegreeAlg.exists_of_domain

end Degree
end

section Finite

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  {f : A →ₐ[k] B} {n : ℕ}

lemma Degree.finrank [Module.Finite k A] (h : Degree f n) :
    Module.finrank k B = Module.finrank k A * n := by
  let := f.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  exact DegreeAlg.finrank_of_finite k h

lemma Degree.finrank_quotient (h : Degree f n) (I : Ideal A) [Module.Finite k (A ⧸ I)] :
    Module.Finite k (B ⧸ I.map f) ∧
      Module.finrank k (B ⧸ I.map f) = Module.finrank k (A ⧸ I) * n := by
  let := f.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  let e : (B ⧸ I.map f) ≃ₐ[k] (A ⧸ I) ⊗[A] B :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).restrictScalars k).trans
      ((Algebra.TensorProduct.comm ..).restrictScalars k)
  have := DegreeAlg.baseChange (A ⧸ I) h
  have := this.finite
  have : Module.Finite k ((A ⧸ I) ⊗[A] B) := .trans (A ⧸ I) _
  exact ⟨.equiv e.symm.toLinearEquiv,e.toLinearEquiv.finrank_eq.trans (by
    exact (DegreeAlg.baseChange _ h).finrank_of_finite k)⟩

end Finite

end OAI.AlgebraicGeometry.Langlands.Affinoid
