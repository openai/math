module

public import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import OAI.AlgebraicGeometry.Langlands.TateAlg.TateSplit

/-!
# Weak Nullstellensatz for strict affinoid algebras
-/

public section

namespace OAI.AlgebraicGeometry.Langlands

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace TateAlg

omit [CompleteSpace K] in
lemma isEmpty_of_isField {σ : Type*} (hf : IsField (TateAlg σ K)) : IsEmpty σ := by
  refine ⟨fun i => ?_⟩
  have hx : X (A := K) i ≠ 0 := by
    intro h
    simpa using congrArg norm h
  obtain ⟨b,hb⟩ := hf.mul_inv_cancel hx
  have := congrArg MvPowerSeries.constantCoeff (congrArg series hb)
  simp [X, -ofPoly_X] at this

end TateAlg

namespace Affinoid

variable {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]

/-- A nil thickening of one closed point is finite. -/
lemma finite_of_map_to_field {F : Type*} [CommRing F] [Algebra K F]
    (hF : IsField F) (g : A →ₐ[K] F) (hg : Function.Surjective g)
    (hn : ∀ x, g x = 0 → IsNilpotent x) :
    Module.Finite K A := by
  have : Nontrivial F := ⟨hF.exists_pair_ne⟩
  have : Nontrivial A := hg.nontrivial
  obtain ⟨n,f,hf,hi⟩ := normalization K A
  have hj : Function.Injective (g.comp f) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, hm⟩ := hn (f x) hx
    exact eq_zero_of_pow_eq_zero (hi (by rw [map_pow, hm, map_zero]) : x ^ m = 0)
  have hf' : (g.comp f).Finite := (.of_surjective g hg : g.Finite).comp hf
  let := (g.comp f).toRingHom.toAlgebra
  have : Module.Finite (TateAlg (Fin n) K) F := hf'
  have hT : IsField (TateAlg (Fin n) K) :=
    isField_of_isIntegral_of_isField hj hF
  have := TateAlg.isEmpty_of_isField K hT
  have hc : (f.toRingHom.comp (algebraMap K _)).Finite :=
    RingHom.Finite.comp hf (.of_surjective _ TateAlg.surjective_algebraMap)
  have he : f.toRingHom.comp (algebraMap K _) = algebraMap K A :=
    RingHom.ext (fun _ => f.commutes _)
  rw [he] at hc
  exact RingHom.finite_algebraMap.mp hc

lemma finite_quotient_pow (I : Ideal A) (hI : I.IsMaximal) (n : ℕ) :
    Module.Finite K (A ⧸ I ^ n) := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [pow_zero, Ideal.one_eq_top]; infer_instance
  have := Affinoid.isClosed K (I ^ n)
  refine finite_of_map_to_field K
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hI)
    (Ideal.Quotient.factorₐ K (Ideal.pow_le_self hn)) ?_ ?_
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)⟩

lemma finite_quotient (I : Ideal A) (hI : I.IsMaximal) : Module.Finite K (A ⧸ I) := by
  rw [← pow_one I]
  exact finite_quotient_pow K I hI 1

end Affinoid
end OAI.AlgebraicGeometry.Langlands
