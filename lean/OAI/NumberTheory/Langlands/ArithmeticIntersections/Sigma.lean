module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! # Sigma inclusions -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory

section Sigma
variable {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
variable {X : Type*} [MeasurableSpace X]

theorem measurableSet_sigma {s : Set (Sigma β)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  unfold Sigma.instMeasurableSpace
  rw [MeasurableSpace.measurableSet_iInf]
  exact Iff.rfl

theorem measurable_sigmaMk (i : ι) : Measurable (Sigma.mk (β := β) i) :=
  fun _ hs => measurableSet_sigma.mp hs i

theorem measurable_sigma {f : Sigma β → X} :
    Measurable f ↔ ∀ i, Measurable (fun y => f ⟨i,y⟩) :=
  ⟨fun h i => h.comp (measurable_sigmaMk i),
    fun h _ hs => measurableSet_sigma.mpr fun i => h i hs⟩

theorem embedding_sigmaMk (i : ι) : MeasurableEmbedding (Sigma.mk (β := β) i) := by
  refine ⟨sigma_mk_injective, measurable_sigmaMk _, fun s hs =>
    measurableSet_sigma.mpr fun j => ?_⟩
  by_cases h : i = j
  · subst j
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · have e : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, he⟩ => h (Sigma.mk.inj he).1
    rw [e]
    exact MeasurableSet.empty
end Sigma

end OAI.NumberTheory.Langlands.ArithmeticIntersections
