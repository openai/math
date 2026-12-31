module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Regular

/-!
# Sets containing no nontrivial continuum

`Dust s` says that every compact preconnected subset of `s` has at most one point.
Totally disconnected sets satisfy this condition. For the converse under compactness
hypotheses, see `BoundaryBumping`.
-/

public section

namespace OAI.GeometricTopology.Continuum

variable {X : Type*} [TopologicalSpace X]

/-- No nontrivial compact connected subsets. Relative closedness, when required, is separate. -/
@[expose] def Dust (s : Set X) : Prop :=
  ∀ ⦃t : Set X⦄, t ⊆ s → IsCompact t → IsPreconnected t → t.Subsingleton

lemma Dust.of_isTotallyDisconnected {s : Set X} (hs : IsTotallyDisconnected s) : Dust s :=
  fun _ ht _ hc => hs _ ht hc

lemma Dust.mono {s t : Set X} (hs : Dust s) (ht : t ⊆ s) : Dust t :=
  fun _ hu => hs (hu.trans ht)

lemma dust_empty : Dust (∅ : Set X) :=
  fun _ h _ _ _ hx => (h hx).elim

end OAI.GeometricTopology.Continuum
