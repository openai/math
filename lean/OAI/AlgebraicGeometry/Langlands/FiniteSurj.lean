module

public import OAI.AlgebraicGeometry.Langlands.HMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.AlgebraicGeometry.Langlands.Banach.ClosedModule
import OAI.AlgebraicGeometry.Langlands.AffinoidNullstellensatz
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Lying over for finite maps in the Berkovich spectrum

Including extension of characters and automatic continuity over a finite map.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands

variable {A B : Type*} [CommRing A] [CommRing B]
  {L : Type*} [Field L] [IsAlgClosed L]

lemma extend_integral [Algebra A B] [Algebra.IsIntegral A B] (g : A →+* L)
    (hle : RingHom.ker (algebraMap A B) ≤ RingHom.ker g) :
    ∃ h : B →+* L, ∀ a, h (algebraMap A B a) = g a := by
  have := RingHom.ker_isPrime g
  obtain ⟨q,_,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker g)
    (⊥ : Ideal B) hle
  have : q.LiesOver (RingHom.ker g) := ⟨he.symm⟩
  let := g.kerLift.toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker g) L :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr g.kerLift_injective
  let h : B ⧸ q →ₐ[A ⧸ RingHom.ker g] L := IsAlgClosed.lift
  exact ⟨h.toRingHom.comp (Ideal.Quotient.mk q), fun a => h.commutes (Ideal.Quotient.mk _ a)⟩


lemma extend_finite {K : Type*} [CommRing K] [Algebra K A] [Algebra K B] [Algebra K L]
    (f : A →ₐ[K] B) (hf : f.Finite) (g : A →ₐ[K] L) (hle : RingHom.ker f ≤ RingHom.ker g) :
    ∃ h : B →ₐ[K] L, h.comp f = g := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨h,he⟩ := extend_integral (B := B) g.toRingHom hle
  change ∀ a, h (f a) = g a at he
  exact ⟨{ h with commutes' := fun k => show h _ = _ by rw [← f.commutes k, he, g.commutes] },
    DFunLike.ext _ _ he⟩


open Polynomial in
lemma extend_eval [Algebra A B] [Module.Finite A B] [Algebra A L]
    (b : B) (z : L) (he : ∀ p : A[X], aeval b p = 0 → aeval z p = 0) :
    ∃ h : B →ₐ[A] L, h b = z := by
  have hf : (aeval (R := A) b).Finite := by
    let := (aeval (R := A) b).toAlgebra
    have : IsScalarTower A A[X] B :=
      .of_algebraMap_eq (fun a => ((aeval b).commutes a).symm)
    exact Module.Finite.of_restrictScalars_finite A A[X] B
  obtain ⟨h,eq⟩ := extend_finite (aeval b) hf (aeval z) (fun p => he p)
  exact ⟨h, by simpa using DFunLike.congr_fun eq X⟩

end OAI.AlgebraicGeometry.Langlands

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

lemma continuous_finite {D : Type*} [SeminormedCommRing D] [NormedAlgebra K D]
    (f : A →ₐ[K] B) (hf : f.Finite) (g : B →ₐ[K] D) (hg : Continuous (g.comp f)) :
    Continuous g := by
  let := f.toAlgebra
  have : IsScalarTower K A B := .of_algebraMap_eq (fun k => (f.commutes k).symm)
  have : ContinuousSMul A B := by
    constructor
    simp only [Algebra.smul_def]
    exact ((continuous f).comp continuous_fst).mul continuous_snd
  have : Module.Finite A B := hf
  have := Banach.isModuleTopology K (A := A) (M := B)
  let := (g.comp f).toAlgebra
  have : ContinuousSMul A D := by
    constructor
    simp only [Algebra.smul_def]
    exact (hg.comp continuous_fst).mul continuous_snd
  let g' : B →ₐ[A] D := { g with commutes' := fun _ => rfl }
  exact IsModuleTopology.continuous_of_linearMap g'.toLinearMap

lemma continuous_surjective {D : Type*} [SeminormedCommRing D] [NormedAlgebra K D]
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (g : B →ₐ[K] D)
    (hg : Continuous (g.comp f)) : Continuous g :=
  continuous_finite f (.of_surjective f hf) g hg

end OAI.AlgebraicGeometry.Langlands.Affinoid

namespace OAI.AlgebraicGeometry.Langlands.Berk

universe u

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

variable (K) in
omit [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma exists_closed (x : Berk A) :
    ∃ (L : Type u) (_ : NormedField L) (_ : NormedAlgebra K L)
      (_ : IsUltrametricDist L) (_ : IsAlgClosed L) (g : A →ₐ[K] L),
      Continuous g ∧ ∀ a, ‖g a‖ = x a := by
  let L := AlgebraicClosure (x.H K)
  let := spectralNorm.normedField (x.H K) L
  let := spectralNorm.normedAlgebra (x.H K) L
  let : NormedAlgebra K L :=
    ⟨fun c z => by
      rw [Algebra.smul_def, norm_mul, IsScalarTower.algebraMap_apply K (x.H K) L,
        norm_algebraMap', norm_algebraMap']⟩
  refine ⟨L, inferInstance, inferInstance,
    isUltrametricDist_iff_forall_norm_natCast_le_one.mpr ?_, inferInstance,
    (IsScalarTower.toAlgHom K (x.H K) L).comp (x.val K), ?_, ?_⟩
  · intro n
    rw [← map_natCast (algebraMap K L), norm_algebraMap']
    exact IsUltrametricDist.norm_natCast_le_one _ _
  · exact (continuous_algebraMap _ _).comp (x.continuous_val K)
  · intro a
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, norm_algebraMap', norm_val]

lemma mem_range_finite (f : A →ₐ[K] B) (hf : f.Finite) (x : Berk A) :
    x ∈ Set.range (map f) ↔ ∀ a, f a = 0 → x a = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ a ha
    simp [ha]
  intro hx
  obtain ⟨L, _, _, _, _, g, hg, he⟩ := x.exists_closed K
  obtain ⟨h,rfl⟩ := extend_finite f hf g (fun a ha => by
    rw [RingHom.mem_ker, ← norm_eq_zero, he]
    exact hx a ha)
  refine ⟨mapCont h (Affinoid.continuous_finite f hf h hg) (ofField L), ?_⟩
  exact ext he

lemma surjective_finite (f : A →ₐ[K] B) (hf : f.Finite) (hi : Function.Injective f) :
    Function.Surjective (map f) :=
  fun x => (mem_range_finite f hf x).mpr (by simp [map_eq_zero_iff f hi])

lemma mem_range_surjective (f : A →ₐ[K] B) (hf : Function.Surjective f) (x : Berk A) :
    x ∈ Set.range (map f) ↔ ∀ a, f a = 0 → x a = 0 :=
  mem_range_finite f (.of_surjective _ hf) x

variable (K)

lemma nonempty (A : Type*) [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A] [Nontrivial A] : Nonempty (Berk A) := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  have := Affinoid.finite_quotient K I hI
  have := Affinoid.isClosed K I
  let f := Algebra.ofId K (A ⧸ I)
  have hf : f.Finite := RingHom.finite_algebraMap.mpr inferInstance
  obtain ⟨y,-⟩ := surjective_finite f hf f.injective (ofField K)
  exact ⟨map (Ideal.Quotient.mkₐ K I) y⟩

include K

lemma ideal_eq_top (I : Ideal A) (h : ∀ x : Berk A, ∃ a ∈ I, x a ≠ 0) : I = ⊤ := by
  by_contra hI
  have := Affinoid.isClosed K I
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨y⟩ := nonempty K (A ⧸ I)
  obtain ⟨a,ha,hn⟩ := h (map (Ideal.Quotient.mkₐ K I) y)
  exact hn (by rw [map_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero])

lemma isUnit {a : A} (h : ∀ x : Berk A, x a ≠ 0) : IsUnit a :=
  Ideal.span_singleton_eq_top.mp (ideal_eq_top K _ fun x =>
    ⟨a, Ideal.mem_span_singleton_self _, h x⟩)

end OAI.AlgebraicGeometry.Langlands.Berk
