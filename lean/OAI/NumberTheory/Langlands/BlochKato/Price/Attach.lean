module

public import OAI.NumberTheory.Langlands.BlochKato.Price.HomeAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.GlueAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpaceCuts
public import OAI.NumberTheory.Langlands.BlochKato.Price.General

/-!
# Home and attachment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s t : Set I} {φ ψ : Profile k I}

theorem Room.Match.of_common [HomeAPI] {C : Room k s} {D : Room k t}
    (h : φ.Realized (s ∩ t)) (c : C.profile.cut (s ∩ t) ≤ φ)
    (d : D.profile.cut (s ∩ t) ≤ φ) :
    C.Match D := by
  intro p hp
  obtain ⟨E, rfl⟩ := h
  obtain ⟨φ, h, le⟩ := HomeAPI.home E hp
  refine ⟨φ, h, le_trans ?_ le, le_trans ?_ le⟩
  · simpa only [Profile.cut_cut_of _ hp.2] using Profile.cut_mono c (p : Set I)
  · simpa only [Profile.cut_cut_of _ hp.2] using Profile.cut_mono d (p : Set I)

/-- Attach a room D on a subset, via a common profile. -/
theorem attach_common [HomeAPI] [GlueAPI] {C : Room k s} {D : Room k t}
    (sub : t ⊆ s) (ne : t.Nonempty)
    (h : φ.Realized t) (c : C.profile.cut t ≤ φ)
    (d : D.profile ≤ φ) :
    ∃ E : Room k s, C.Embeds E ∧ D.Embeds E := by
  have e : s ∩ t = t := Set.inter_eq_self_of_subset_right sub
  have m : C.Match D := by
    apply Room.Match.of_common (φ := φ)
    · rwa [e]
    · rwa [e]
    · rwa [e, D.profile_cut]
  have : ∃ E : Room k (s ∪ t), C.Embeds E ∧ D.Embeds E := by
    obtain ⟨E, l, r, -⟩ := GlueAPI.glue (by rwa [e]) m
    exact ⟨_, l, r⟩
  rwa [Set.union_eq_self_of_subset_right sub] at this

namespace Profile

variable [HomeAPI]

/-- A patch phase stays maximal even against unrestricted profiles. -/
theorem Phase.fixed {p : Finset I} (h : φ.Phase p) (hp : Active s p)
    (C : Room k s) (le : φ ≤ C.profile) :
    C.profile.cut p = φ := by
  obtain ⟨ψ, g, r⟩ := HomeAPI.home C hp
  have l := le_cut h.cut le
  exact le_antisymm (r.trans_eq (h.eq g.realized (l.trans r)).symm) l

theorem Space.fixed (h : φ.Space t) (sub : t ⊆ s) (C : Room k s)
    (le : φ ≤ C.profile) :
    C.profile.cut t = φ := by
  apply le_antisymm _ (le_cut h.cut le)
  rw [← h.cut]
  refine cut_le_cut h.nonempty fun p hp => Eq.le ?_
  exact (h.phase hp).fixed ⟨hp.1, hp.2.trans sub⟩ C ((cut_le h.nn _).trans le)

/-- Every phase has phase faces. -/
theorem Phase.isSpace [GlueAPI] [ProfileAPI] (h : φ.Phase s) (ne : s.Nonempty) :
    φ.Space s := by
  refine ⟨ne, h.cut, ?_⟩
  intro p hp
  obtain ⟨C, rfl⟩ := h.realized
  obtain ⟨ψ, g, le⟩ := HomeAPI.home C hp
  obtain ⟨D, rfl⟩ := g.realized
  obtain ⟨E, l, r⟩ := attach_common (D := D) hp.2 hp.1 g.realized le le_rfl
  rwa [h.eq ⟨E, rfl⟩ l.profile, g.fixed hp E r.profile]

end Profile

end OAI.NumberTheory.Langlands.BlochKato.Price
