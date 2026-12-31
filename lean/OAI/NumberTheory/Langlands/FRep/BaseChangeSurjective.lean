module

public import OAI.NumberTheory.Langlands.FRep.FiniteCocycles
import OAI.NumberTheory.Langlands.FRep.Contract
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Surjectivity under finite coefficients
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {E : Type} [NontriviallyNormedField E] [CompleteSpace E]
    {L : Type} [NormedField L] [NormedAlgebra E L]
    {G : Type} [Group G] [TopologicalSpace G]
    {X : FRep E G}

private lemma continuous_projection (h : X.FiniteCocycles L)
    (c : (X.baseChange L).Z1) (r : L →ₗ[E] E) (f : X →ₗ[E] E) :
    Continuous (fun g => f (contract r (c g))) := by
  obtain ⟨S, hS, hc⟩ := h c
  let m : (L ⊗[E] X) →ₗ[L] L := X.baseChangeCoeff f
  let T := S.map (m.restrictScalars E)
  have mem (g) : m (c g) ∈ T := ⟨c g, hc g, rfl⟩
  have he : Continuous (fun g => (⟨_,mem g⟩ : T)) := (c.continuous m).subtype_mk _
  simp_rw [X.contract_coeff]
  exact (r.comp T.subtype).continuous_of_finiteDimensional.comp he

lemma FiniteCocycles.surjective_baseChangeH1 (h : X.FiniteCocycles L) :
    Function.Surjective (X.baseChangeH1 L) := by
  intro z
  obtain ⟨c,rfl⟩ := (X.baseChange L).mkH1_surjective z
  obtain ⟨S, hS, hc⟩ := h c
  let b := Module.Basis.ofVectorSpace E L
  obtain ⟨s,hs⟩ := (eventually_contract_repr_on b S).exists
  let d (i) : X.Z1 := .mk (fun g => contract (b.coord i) (c g))
    (fun g g' => by rw [c.map_mul, map_add, X.contract_intertwines])
    (continuous_projection h c (b.coord i))
  have e : ∑ i ∈ s, b i • X.extendZ1 L (d i) = c := by
    ext g
    change Z1.eval g (∑ i ∈ s, _) = _
    rw [map_sum]
    change (∑ i ∈ s, b i • ((1 : L) ⊗ₜ[E] d i g)) = _
    simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact hs _ (hc g)
  refine ⟨∑ i ∈ s, b i ⊗ₜ[E] X.mkH1 (d i), ?_⟩
  simpa using congrArg (X.baseChange L).mkH1 e

end OAI.NumberTheory.Langlands.FRep
