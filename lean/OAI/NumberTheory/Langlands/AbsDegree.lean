module

public import OAI.NumberTheory.Langlands.LocalFieldBasic

/-!
# Multiplicativity of absolute degree
-/

public section

namespace OAI.NumberTheory.Langlands

open Module

variable (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L]

theorem primeBase_isClosed : IsClosed (primeBase K : Set K) :=
  Subfield.isClosed_topologicalClosure _

theorem absDegree_eq_one_of_dense (h : DenseRange (Rat.cast : ℚ → K)) :
    absDegree K = 1 := by
  apply (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).mpr
  intro x
  have hx : x ∈ primeBase K :=
    h.induction_on x (primeBase_isClosed K) (SubfieldClass.ratCast_mem _)
  exact ⟨⟨x, hx⟩, mul_one _⟩

variable [Algebra K L] [NormSMulClass K L]

theorem absDegree_mul_finrank [CompleteSpace K] :
    absDegree K * finrank K L = absDegree L := by
  -- The embedding identifies the two prime bases.
  have hin : primeBase K ≤ (primeBase L).comap (algebraMap K L) :=
    Subfield.topologicalClosure_minimal _ bot_le
      ((primeBase_isClosed L).preimage (isometry_algebraMap K L).continuous)
  have : CompleteSpace (primeBase K) := (primeBase_isClosed K).completeSpace_coe
  let f := algebraMap (primeBase K) L
  have hf : Isometry f := (isometry_algebraMap K L).comp isometry_subtype_coe
  have hout : primeBase L ≤ f.fieldRange :=
    Subfield.topologicalClosure_minimal _ bot_le hf.isClosedEmbedding.isClosed_range
  let : Algebra (primeBase K) (primeBase L) :=
    (f.codRestrict _ fun x ↦ hin x.prop).toAlgebra
  have : IsScalarTower (primeBase K) (primeBase L) L :=
    .of_algebraMap_eq fun _ ↦ rfl
  have he : finrank (primeBase K) (primeBase L) = 1 := by
    apply (finrank_eq_one_iff_of_nonzero' (1 : primeBase L) one_ne_zero).mpr
    intro y
    obtain ⟨x, hx⟩ := hout y.prop
    refine ⟨x, ?_⟩
    rw [Algebra.smul_def, mul_one]
    exact Subtype.ext hx
  rw [absDegree, absDegree, finrank_mul_finrank,
    ← finrank_mul_finrank (primeBase K) (primeBase L) L, he, one_mul]

theorem modulus_algebraMap [LocalFld K] [LocalFld L] (x : K) :
    modulus L (algebraMap K L x) = modulus K x ^ finrank K L := by
  ext
  rw [coe_modulus, norm_algebraMap'', ← absDegree_mul_finrank K L, pow_mul,
    NNReal.coe_pow, coe_modulus]

end OAI.NumberTheory.Langlands
