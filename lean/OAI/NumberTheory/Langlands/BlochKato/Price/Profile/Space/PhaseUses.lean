module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpaceReindex
public import OAI.NumberTheory.Langlands.BlochKato.Price.PullWidth

/-!
# Using phase spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

namespace Profile.Space

variable [PhaseAPI]
variable {k I J L : Type} [NormedField k] [IsUltrametricDist k]
    {s : Set I} {t : Set J} {u : Set L} {φ : Profile k I}

theorem isPhase (h : φ.Space s) : φ.Phase s :=
  (PhaseAPI.phase_iff h.nonempty).mpr h

theorem occurs (h : φ.Space s) : φ.Occurs s :=
  h.isPhase.realized.occurs

theorem joint {t : Set I} {ψ : Profile k I}
    (h : φ.Space s) (h' : ψ.Space t) (overlap : (s ∩ t).Nonempty)
    (eq : φ.cut (s ∩ t) = ψ.cut (s ∩ t)) :
    ∃ ξ : Profile k I,
      ξ.Space (s ∪ t) ∧ ξ.cut s = φ ∧ ξ.cut t = ψ ∧
      (∀ p q : Finset I, (↑p : Set I) = s → (↑q : Set I) = t →
        ξ.width (p ∪ q) = φ.width p + ψ.width q - φ.width (p ∩ q)) := by
  obtain ⟨C, rfl⟩ := h.isPhase.realized
  obtain ⟨D, rfl⟩ := h'.isPhase.realized
  obtain ⟨E, hE, l, r, w⟩ := PhaseAPI.amalgamate h h' overlap eq
  refine ⟨_, hE, l, r, ?_⟩
  rintro p q rfl rfl
  rw [E.profile_width (by simp), C.profile_width (p := p) (by rfl),
    D.profile_width (by rfl), C.profile_width (by simp)]
  exact w p q rfl rfl

end Profile.Space

end OAI.NumberTheory.Langlands.BlochKato.Price
