module

public import OAI.NumberTheory.Langlands.BlochKato.Price.HomeTargets
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.Space.PhaseUses
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.General
import OAI.NumberTheory.Langlands.BlochKato.Price.Attach

/-!
# Amalgamation and simultaneous licenses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s t : Set I} {φ ψ : Profile k I}
variable [SpaceAPI] [ProfileAPI]

/-- Passing from occurring profiles to true phases on the named labels. -/
theorem Profile.Occurs.toSpace (h : φ.Occurs s) (ne : s.Nonempty) :
    ∃ ψ : Profile k I, ψ.Space s ∧ φ ≤ ψ := by
  obtain ⟨J, u, C, f, maps, rfl⟩ := h
  obtain ⟨D, perf, emb⟩ := PhaseAPI.perfect C ⟨_, maps ne.choose_spec⟩
  exact ⟨_, perf.space.atlas.pull_cut maps ne, Profile.cut_mono (Profile.pull_mono emb.profile _) _⟩

theorem deriveAmalgamation (C : Room k s) (D : Room k t)
    (ne : (s ∩ t).Nonempty) : Amalgamation C D := by
  have sub : s ∩ t ⊆ s ∪ t := Set.inter_subset_left.trans Set.subset_union_left
  have weak : C.Compatible D → C.Match D := by
    rintro ⟨φ, h, l, r⟩
    obtain ⟨ψ, g, le⟩ := h.toSpace (ne.mono sub)
    exact Room.Match.of_common (g.face sub ne).isPhase.realized
      (Profile.cut_mono (l.trans le) _) (Profile.cut_mono (r.trans le) _)
  refine ⟨⟨?_, weak⟩, ⟨GlueAPI.glue ne, ?_⟩, fun _ h => Room.Match.of_common h.realized⟩
  · intro m
    obtain ⟨E, l, r, -⟩ := GlueAPI.glue ne m
    exact ⟨_, E.occurs, l.profile, r.profile⟩
  · rintro ⟨E, l, r, -⟩
    exact weak ⟨_, E.occurs, l.profile, r.profile⟩

theorem deriveSimultaneous {J : Type} {t : J → Set I} (C : ∀ j, Room k (t j))
    (hs : s.Nonempty) (ne : ∀ j, (t j).Nonempty) (sub : ∀ j, t j ⊆ s) :
    Simultaneous s C := by
  have weak (φ : Profile k I) (h : φ.Occurs s)
      (l : ∀ j, (C j).profile ≤ φ) : Licenses s C := by
    obtain ⟨ψ, g, le⟩ := h.toSpace hs
    exact ⟨ψ, g, fun j => (l j).trans le⟩
  refine ⟨⟨fun ⟨φ, h, l⟩ => ⟨φ, h.occurs, l⟩, fun ⟨φ, h, l⟩ => weak φ h l⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨φ, h, l⟩
    obtain ⟨D, -, e⟩ := PhaseAPI.simultaneous h C ne sub l
    exact ⟨D, e⟩
  · rintro ⟨D, e⟩
    exact weak _ D.occurs (fun j => (e j).profile)

end OAI.NumberTheory.Langlands.BlochKato.Price
