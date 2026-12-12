module

public import Mathlib.Topology.Compactness.Compact

/-!
# Ultralimits of sets via ultralimits of witnesses
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Topology Set

variable {I X : Type} [TopologicalSpace X]

/-- Ultrafilter limit of sets. Equivalently, every neighborhood of `x` meets almost all
of the sets. We formulate it as: given any large set of indices and neighborhood,
some index therein works. -/
def ulim (U : Ultrafilter I) (S : I → Set X) : Set X :=
  {x | ∃ᶠ p in (U : Filter I) ×ˢ 𝓝 x, p.2 ∈ S p.1}

namespace ulim

variable {U : Ultrafilter I} {S : I → Set X} {x : X}

lemma isClosed (U : Ultrafilter I) (S : I → Set X) : IsClosed (ulim U S) := by
  refine isClosed_iff_frequently.mpr ?_
  intro x hx h
  obtain ⟨D, hD, V, hV, h⟩ := mem_prod_iff.mp h
  obtain ⟨y, hy, hyV⟩ := (hx.and_eventually (eventually_eventually_nhds.mpr hV)).exists
  exact hy (mem_prod_iff.mpr ⟨D, hD, V, hyV, h⟩)

lemma of_witness {J : Type} {V : Filter J} [NeBot V] {i : J → I} {y : J → X}
    (hi : Tendsto i V U) (hy : Tendsto y V (𝓝 x))
    (h : ∀ᶠ j in V, y j ∈ S (i j)) : x ∈ ulim U S := by
  intro bad
  exact h.frequently ((hi.prodMk hy).eventually bad)

/-- To reason about a specified point of the limiting set, one may refine the index
so it becomes the limit of a net of witnesses. -/
lemma witness (hx : x ∈ ulim U S) :
    ∃ (J : Type) (V : Ultrafilter J) (i : J → I) (y : J → X),
      Tendsto i V U ∧ Tendsto y V (𝓝 x) ∧ ∀ᶠ j in V, y j ∈ S (i j) := by
  have := frequently_iff_neBot.mp hx
  obtain ⟨h₁, h₂⟩ := le_inf_iff.mp (@Ultrafilter.of_le _ _ this)
  exact ⟨_, _, _, _, tendsto_fst.mono_left h₁, tendsto_snd.mono_left h₁,
    le_principal_iff.mp h₂⟩

lemma mono {T : I → Set X} (h : ∀ᶠ i in U, S i ⊆ T i) :
    ulim U S ⊆ ulim U T := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  exact of_witness hi hy ((hi.eventually h).mp (he.mono fun _ hmem hsub => hsub hmem))

lemma union (U : Ultrafilter I) (S T : I → Set X) :
    ulim U (fun i => S i ∪ T i) = ulim U S ∪ ulim U T :=
  Set.ext fun _ => frequently_or_distrib

lemma subset_closed {C : Set X} (hc : IsClosed C) (h : ∀ᶠ i in U, S i ⊆ C) :
    ulim U S ⊆ C := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  apply hc.mem_of_tendsto hy
  filter_upwards [hi.eventually h, he] with j hj hj' using hj hj'

lemma empty (h : ∀ᶠ i in U, S i = ∅) : ulim U S = ∅ :=
  subset_empty_iff.mp (subset_closed isClosed_empty (h.mono fun _ hi => hi.subset))

end ulim

end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
