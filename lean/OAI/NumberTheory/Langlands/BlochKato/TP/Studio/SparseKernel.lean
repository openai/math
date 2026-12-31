module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Thin.SparseSet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pick
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Fast

/-!
# A criterion for construction of a packet space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Sparse transform tests per level suffice for membership; at zero,
only equality across colors will be tested. -/
def SparseKernel (N : Submodule ℝ (Seam G)) : Prop :=
  ∀ K : OpenNormalSubgroup G, ∃ X : Set ℝ, Thin X ∧
    ∀ p : Seam G, p.Level K → ∀ d : ℝ → ℂ,
      (∀ t ∈ X, t ≠ 0 → d t = 0) →
      (∀ g t, t ∈ X → pick (traceAt g p.bal) t = d t) → p ∈ N

universe u

def SparseKernel.Theorem : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] (N : Submodule ℝ (Seam G)), SparseKernel N →
    (∀ p ∈ N, p.flip ∈ N) → (∀ p ∈ N, ∀ t, p.translate t ∈ N) →
    ∃ P : Packets G, P.null = N ∧ P.Fast

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
