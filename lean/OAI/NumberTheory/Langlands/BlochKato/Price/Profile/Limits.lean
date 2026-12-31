module

public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseResult
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Limit
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Limit.Harvest
import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.Space.PhaseUses
import OAI.NumberTheory.Langlands.SpaceAlong

/-!
# Limits of phase spaces
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter Topology
open scoped Classical

theorem Profile.restrict_continuous {k I J : Type} [Field k] (f : J → I) (t : Set J) :
    Continuous (fun φ : Profile k I => (φ.pull f).cut t) := by
  refine continuous_pi fun u => ?_
  by_cases hu : u.On t
  · simp only [cut_of hu, pull]
    exact continuous_apply _
  · simp only [cut_missing hu]
    exact continuous_const

namespace Profile.Space

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s t : Set I} {φ ψ : Profile k I}
variable [SpaceAPI]

theorem regular (h : φ.Space s) : φ.Regular s :=
  ⟨h.isPhase.realized, fun m ne => (h.atlas.pull_cut m ne).isPhase.realized⟩

attribute [local instance] ultraAPI

variable {J : Type} (U : Ultrafilter J) {v : J → Profile k I}

private theorem realizeLimit (ne : s.Nonempty) (sp : ∀ j, (v j).Space s)
    (bd : ∀ a ∈ s, ∀ b ∈ s, ∃ B, ∀ᶠ j in U, (v j).dist a b ≤ B) :
    ∃ φ : Profile k I, φ.Realized s ∧ Tendsto v U (𝓝 φ) ∧
      ∀ a ∈ s, ∀ b ∈ s, Tendsto (fun j => (v j).dist a b) U (𝓝 (φ.dist a b)) := by
  choose C perf eq using fun j => PhaseAPI.realize (sp j)
  obtain ⟨E, ⟨L⟩⟩ := UltraAPI.limit ne U C (by
    intro a ha b hb
    obtain ⟨B, h⟩ := bd a ha b hb
    refine ⟨B, h.mono fun j hj => ?_⟩
    rw [← (C j).profile_width (by simp [Set.insert_subset_iff, ha, hb]), eq]
    exact hj)
  refine ⟨_, ⟨E, rfl⟩, ?_, ?_⟩
  · rw [← (show (fun j => (C j).profile) = v from funext eq)]
    apply L.harvest_profile
    intro t ht hq
    obtain ⟨p, hp, h⟩ := ht.exists_active ne
    exact ⟨p, Eventually.of_forall fun j => (perf j).attains hp h hq⟩
  · intro a ha b hb
    have hp : Active s {a, b} := ⟨by simp, by simp [Set.insert_subset_iff, ha, hb]⟩
    simpa only [dist, ← Room.profile_width _ hp.2, eq] using L.width hp

/-- The profiles converge, to a regular profile; distances converge too. -/
theorem limit (ne : s.Nonempty) (sp : ∀ j, (v j).Space s)
    (bd : ∀ a ∈ s, ∀ b ∈ s, ∃ B, ∀ᶠ j in U, (v j).dist a b ≤ B) :
    ∃ φ : Profile k I, φ.Regular s ∧ Tendsto v U (𝓝 φ) ∧
      ∀ a ∈ s, ∀ b ∈ s, Tendsto (fun j => (v j).dist a b) U (𝓝 (φ.dist a b)) := by
  obtain ⟨φ, r, t, d⟩ := realizeLimit U ne sp bd
  refine ⟨φ, ⟨r, ?_⟩, t, d⟩
  intro L f u h n
  obtain ⟨ψ, a, b, -⟩ := realizeLimit U n (fun j => (sp j).atlas.pull_cut h n) (by
    intro x hx y hy
    simpa only [cut_dist _ hx hy, pull_dist] using bd _ (h hx) _ (h hy))
  rwa [← tendsto_nhds_unique b (((restrict_continuous f u).tendsto φ).comp t)]

end Profile.Space

end OAI.NumberTheory.Langlands.BlochKato.Price
