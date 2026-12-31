module

public import OAI.NumberTheory.Langlands.FRep.Cocycles

/-!
# Continuity after an additive map
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
    [IsTopologicalRing k] {X : FRep k G}

lemma Z1.continuous_additive {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (c : X.Z1) (f : X →+ M)
    (hf : ∀ x, Continuous (fun a : k => f (a • x))) :
    Continuous (fun g => f (c g)) := by
  let b := Module.finBasis k X
  have eq (g) : f (c g) = ∑ i, f ((b.coord i) (c g) • b i) := by
    rw [← map_sum]
    exact congrArg f (b.sum_repr (c g)).symm
  simp_rw [eq]
  exact continuous_finsetSum _ fun i _ => (hf (b i)).comp (c.continuous (b.coord i))

end OAI.NumberTheory.Langlands.FRep
