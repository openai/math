module
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Row

/-!
# Averaging over the subdivision net
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open Filter Topology MeasureTheory

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev net (Ω : Jordan μ) : Filter (Finpartition Ω) :=
  (Ultrafilter.of (atBot : Filter (Finpartition Ω)) : Filter (Finpartition Ω))

def Mean (Ω : Jordan μ) (f : G → E) (v : E) : Prop :=
  ∃ h : 0 < μ.real Ω,
    Tendsto (fun p => (row h p).read (f ∘ (row h p).center)) (net Ω) (𝓝 v)

namespace Mean

variable {Ω : Jordan μ} {f : G → E} {v : E}

theorem pos (m : Mean Ω f v) : 0 < μ.real Ω :=
  m.choose

theorem tendsto (m : Mean Ω f v) (h : 0 < μ.real Ω) :
    Tendsto (fun p => (row h p).read (f ∘ (row h p).center)) (net Ω) (𝓝 v) :=
  m.choose_spec

lemma term {h : 0 < μ.real Ω} {S : Set E} (cv : Convex ℝ S)
    (mem : ∀ x ∈ Ω, f x ∈ S) (p : Finpartition Ω) :
    (row h p).read (f ∘ (row h p).center) ∈ S :=
  (row h p).read_mem cv (fun i =>
    mem _ ((row_ok h p i).2.2.1 (row_ok h p i).2.2.2))


theorem mem (m : Mean Ω f v) {S : Set E} (cv : Convex ℝ S) (cl : IsClosed S)
    (mem : ∀ x ∈ Ω, f x ∈ S) : v ∈ S :=
  cl.mem_of_tendsto (m.tendsto m.pos) (Eventually.of_forall (term cv mem))

theorem hull (m : Mean Ω f v) : v ∈ closedConvexHull ℝ (f '' Ω) :=
  m.mem (convex_closedConvexHull ..) (isClosed_closedConvexHull ..)
    (fun _ hx => subset_closedConvexHull ⟨_,hx,rfl⟩)

theorem exists_in (pos : 0 < μ.real Ω)
    (t : ContinuousOn f (closure (Ω : Set G))) {S : Set E}
    (cv : Convex ℝ S) (complete : IsComplete S)
    (mem : ∀ x ∈ Ω, f x ∈ S) : ∃ v ∈ S, Mean Ω f v := by
  have sub : convexHull ℝ (f '' Ω) ⊆ S :=
    convexHull_min (Set.image_subset_iff.mpr mem) cv
  have tb : TotallyBounded (convexHull ℝ (f '' Ω)) :=
    TotallyBounded.convexHull ((Ω.isJordan.compact.image_of_continuousOn t).totallyBounded.subset
      (Set.image_mono subset_closure))
  have k : IsCompact (closure (convexHull ℝ (f '' Ω))) :=
    tb.closure.isCompact_of_isComplete
      (by
        intro l c e
        obtain ⟨x,_,t⟩ := complete l c (e.trans
          (principal_mono.mpr (closure_minimal sub complete.isClosed)))
        have := c.1
        exact ⟨x,isClosed_closure.mem_of_tendsto (show Tendsto id l (𝓝 x) from t)
          (le_principal_iff.mp e),t⟩)
  obtain ⟨v,hv,r⟩ := k.ultrafilter_le_nhds'
    ((Ultrafilter.of (atBot : Filter (Finpartition Ω))).map
      (fun p => (row pos p).read (f ∘ (row pos p).center))) (by
        rw [Ultrafilter.mem_map]
        exact Filter.Eventually.of_forall fun p => subset_closure
          (term (convex_convexHull ..)
            (fun _ hx => subset_convexHull ℝ (f '' Ω) ⟨_,hx,rfl⟩) p))
  exact ⟨_,closure_minimal sub complete.isClosed hv,pos,r⟩

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma send (m : Mean Ω f v) (L : E →ₗ[ℝ] U) {S : Set E}
    (cv : Convex ℝ S) (mem : ∀ x ∈ Ω, f x ∈ S)
    (ct : ContinuousWithinAt L S v) :
    Mean Ω (L ∘ f) (L v) := by
  have t := tendsto_nhdsWithin_iff.mpr
    ⟨m.tendsto m.pos, Eventually.of_forall (term cv mem)⟩
  refine ⟨m.pos, ?_⟩
  apply (ct.tendsto.comp t).congr
  intro
  simp [Rain.read]

end Mean

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
