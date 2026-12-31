module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Embeds
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceOccurs
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler
public import OAI.NumberTheory.Langlands.BlochKato.Price.Hom

/-!
# Basic interface for phase arguments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

/-- Elementary profile properties used in the phase arguments.
Break dependence on the details of the environment definition. -/
class ProfileAPI : Prop where
  hom {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
    {C : Room k s} {D : Room k t} (F : C.Hom D) :
    C.profile ≤ D.profile
  attains {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
    {C : Room k s} {D : Room k t} (F : C.Hom D) {p : Set I} {u : Test k I}
    (hu : u.On s) (h : C.Attains u p) (eq : C.profile u = D.profile u) :
    D.Attains u p
  ordinary {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
    {φ ψ : Profile k I}
    (f : φ.Occurs s) (g : ψ.Occurs s) (le : φ ≤ ψ) {x : Plain k I} (hx : x.On s) :
    φ x.test = ψ x.test

namespace Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s t u : Set I} {C : Room k s} {D : Room k t} {E : Room k u}

namespace Embeds

theorem refl (C : Room k s) : C.Embeds C :=
  ⟨.id C, fun _ => Function.injective_id, Function.injective_id⟩

theorem trans (h : C.Embeds D) (g : D.Embeds E) : C.Embeds E := by
  obtain ⟨F, hf⟩ := h
  obtain ⟨G, hg⟩ := g
  exact ⟨G.comp F, fun i => (hg.site _).comp (hf.site i), hg.map.comp hf.map⟩

theorem profile [ProfileAPI] (h : C.Embeds D) : C.profile ≤ D.profile :=
  ProfileAPI.hom h.choose

end Embeds
end Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I} [ProfileAPI]

theorem Profile.Occurs.width_eq {φ ψ : Profile k I}
    (f : φ.Occurs s) (g : ψ.Occurs s) (le : φ ≤ ψ)
    {p : Finset I} (hp : (p : Set I) ⊆ s) :
    φ.width p = ψ.width p := by
  rw [Profile.width, Profile.width, ProfileAPI.ordinary f g le (Plain.on_two hp)]

theorem Room.width_of_le {C D : Room k s} (le : C.profile ≤ D.profile)
    {p : Finset I} (hp : (p : Set I) ⊆ s) :
    C.width p = D.width p := by
  rw [← C.profile_width hp, ← D.profile_width hp]
  exact C.occurs.width_eq D.occurs le hp

end OAI.NumberTheory.Langlands.BlochKato.Price
