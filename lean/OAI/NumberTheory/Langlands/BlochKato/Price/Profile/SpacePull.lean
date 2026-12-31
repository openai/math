module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpaceCuts
public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull

/-!
# Pullbacks and faces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Profile

theorem face_pull {k I J : Type} [Field k] (φ : Profile k I)
    {s : Set I} {f : J → I} (hf : ∀ j, f j ∈ s) :
    (φ.cut s).pull f = φ.pull f := by
  rw [cut_pull, Set.eq_univ_of_forall (show ∀ j, j ∈ f ⁻¹' s from hf), cut_univ]

theorem Space.sub_pull {k I J : Type} [NormedField k] [IsUltrametricDist k]
    {φ ψ : Profile k I} {s t : Set I}
    (h : φ.Space s) (h' : ψ.Space t) (sub : t ⊆ s) (le : ψ ≤ φ)
    {f : J → I} (hf : ∀ j, f j ∈ t) :
    φ.pull f = ψ.pull f := by
  rw [← h.face_eq h' sub le, face_pull _ hf]

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
