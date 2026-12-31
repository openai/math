module

public import OAI.NumberTheory.Langlands.FRep.FiniteCocycles
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FRep.Extension
import OAI.NumberTheory.Langlands.FRep.Contract
import OAI.NumberTheory.Langlands.Baire
import Mathlib.Topology.Algebra.Algebra

/-!
# Finite coefficients for cocycles via Baire
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {E : Type} [NontriviallyNormedField E] [CompleteSpace E]
    [IsUltrametricDist E] [CharZero E]
    (L : Type) [NormedField L] [NormedAlgebra E L] [IsAlgClosure E L]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma IsContinuous.finiteCocycles {X : FRep E G} (h : X.IsContinuous) :
    X.FiniteCocycles L := by
  intro c
  let b := Module.finBasis E X
  let f (i) := X.baseChangeCoeff (L := L) (b.coord i)
  let y (i) : c.extension →ₗ[L] L := f i ∘ₗ LinearMap.fst L _ L
  have h' : (X.baseChange L).IsContinuous := h.baseChange (continuous_algebraMap E L)
  obtain ⟨K,hK,hc⟩ := (c.extension_isContinuous h').exists_finite_coeff E
    (fun _ : Unit => (0,1)) y
  let m := K.toSubmodule.subtype.rTensor X
  have : FiniteDimensional E K.toSubmodule := hK
  refine ⟨LinearMap.range m, by infer_instance, fun g => ?_⟩
  rw [← X.sum_baseChangeCoeff b (c g)]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have hfg : f i (c g) ∈ K := by
    have e : f i ((X.baseChange L).ρ g 0 + (1 : L) • c g) ∈ K := hc g () i
    simpa using e
  exact ⟨(⟨_,hfg⟩ : K.toSubmodule) ⊗ₜ[E] b i, rfl⟩

end OAI.NumberTheory.Langlands.FRep
