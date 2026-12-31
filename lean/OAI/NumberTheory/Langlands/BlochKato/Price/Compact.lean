module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Successive
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Limit.Embedding
import OAI.NumberTheory.Langlands.BlochKato.Price.Remote.Projection
import OAI.NumberTheory.Langlands.BlochKato.Price.ProfileProof
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.BlochKato.Price.Limit
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Limit.Harvest
import Mathlib.Order.Zorn
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Profile compactness and existence of phases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter Topology
open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I}

attribute [local instance] profileAPI ultraAPI

private theorem attain {p : Finset I} (hp : p.Nonempty) (C : Room k (p : Set I))
    {t : Test k I} (ht : t.On p) (hq : t.Q ≠ 0) :
    ∃ D : Room k (p : Set I), Nonempty (C.Hom D) ∧
      C.profile = D.profile ∧ D.Attains t p := by
  by_cases h : t.P = 0
  · let u : Test _ _ := ⟨t.Q, t.Q, le_rfl⟩
    obtain ⟨D, ⟨f⟩, le, -, x, live, one, -⟩ := Remote.normalize
      ⟨hp, subset_rfl⟩ (.id C) (t := u) ⟨ht.2, ht.2⟩ hq
    refine ⟨D, ⟨f⟩, f.pass.dominates.antisymm le, x, live, one, ?_⟩
    rw [D.profile_zero_P h, h]
    simp
  obtain ⟨D, ⟨f⟩, le, -, att⟩ := Remote.normalize
    ⟨hp, subset_rfl⟩ (.id C) ht h
  exact ⟨D, ⟨f⟩, f.pass.dominates.antisymm le, att⟩

namespace Room

variable {p : Finset I}

def Rich (C : Room k (p : Set I)) : Prop :=
  ∀ {t : Test k I}, t.On p → t.Q ≠ 0 → C.Attains t p

private lemma kept {J : Type} (U : Ultrafilter J)
    (D : J → Room k s) (E : Room k s) (L : Ultra.Limit U D E) (A : Room k s)
    (ae : ∀ᶠ j in U, Nonempty (A.Hom (D j)) ∧ A.profile = (D j).profile) :
    Nonempty (A.Hom E) ∧ A.profile = E.profile := by
  obtain ⟨f⟩ := L.hom (ae.mono fun _ h => h.1)
  refine ⟨⟨f⟩, le_antisymm (ProfileAPI.hom f) (fun t => ?_)⟩
  by_cases ht : t.On s
  · exact L.le_limit ht (tendsto_const_nhds.congr'
      (ae.mono fun _ h => congrFun h.2 t))
  simp [profile, ht]

theorem enrich (ne : p.Nonempty) (C : Room k (p : Set I)) :
    ∃ D : Room k (p : Set I), Nonempty (C.Hom D) ∧
      C.profile = D.profile ∧ D.Rich := by
  let T := {t : Test k I // t.On p ∧ t.Q ≠ 0}
  let rel (D E : Room k (p : Set I)) := Nonempty (D.Hom E) ∧ D.profile = E.profile
  have step (t : T) (D : Room k (p : Set I)) :
      ∃ E, rel D E ∧ ∀ F, rel E F → F.Attains t.1 p := by
    obtain ⟨E, emb, eq, att⟩ := attain ne D t.2.1 t.2.2
    exact ⟨E, ⟨emb, eq⟩, fun F h =>
      ProfileAPI.attains h.1.some t.2.1 att (congrFun h.2 _)⟩
  obtain ⟨D, ⟨emb, eq⟩, ok⟩ := successive ne C rel
    (fun _ => ⟨⟨.id _⟩, rfl⟩)
    (fun h g => ⟨⟨g.1.some.comp h.1.some⟩, h.2.trans g.2⟩)
    (fun h => h.1)
    kept (fun t : T => fun A => A.Attains t.1 p)
    (fun t A _ => step t A)
  exact ⟨D, emb, eq, fun {t} ht hq => ok ⟨t, ht, hq⟩⟩

/-- Profiles on p realizable with width in W and extending (by Hom)
every room in R. -/
def scene (W : Set ℝ) (R : Set (Room k (p : Set I))) : Set (Profile k I) :=
  {φ | ∃ C : Room k (p : Set I), C.width p ∈ W ∧
     (∀ A ∈ R, Nonempty (A.Hom C)) ∧ C.profile = φ}

theorem scene_compact (ne : p.Nonempty) {W : Set ℝ} (Wc : IsCompact W)
    (R : Set (Room k (p : Set I))) : IsCompact (scene W R) := by
  have hp : Active (p : Set I) p := ⟨ne, subset_rfl⟩
  have chooseRich (φ) (h : φ ∈ scene W R) :
      ∃ D : Room k (p : Set I), D.Rich ∧ D.width p ∈ W ∧
        (∀ A ∈ R, Nonempty (A.Hom D)) ∧ D.profile = φ := by
    obtain ⟨C, w, emb, rfl⟩ := h
    obtain ⟨D, ⟨f⟩, eq, r⟩ := enrich ne C
    exact ⟨D, r, by rwa [f.width subset_rfl],
      fun A h => ⟨f.comp (emb A h).some⟩, eq.symm⟩
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro U mem
  have : Nonempty (Room k (p : Set I)) := by
    obtain ⟨_, C, -⟩ := (show ∀ᶠ φ in U, φ ∈ scene W R from mem).exists
    exact ⟨C⟩
  choose! D rich w emb eq using chooseRich
  obtain ⟨B, b⟩ := Wc.bddAbove
  have high : ∀ᶠ φ in U, φ ∈ scene W R := mem
  obtain ⟨E, ⟨L⟩⟩ := UltraAPI.limit ne.to_set U D (by
    intro x hx y hy
    have h : Active (p : Set I) {x, y} := ⟨by simp, by simp [Set.insert_subset_iff, hx, hy]⟩
    exact ⟨B, high.mono fun φ m =>
      ((D φ).width_mono h hp h.2).trans (b (w φ m))⟩)
  have t := L.harvest_profile fun u hu hq => ⟨p, high.mono fun φ m => rich φ m hu hq⟩
  refine ⟨_, ⟨E, ?_, ?_, rfl⟩, tendsto_id'.mp
    (t.congr' (high.mono fun φ m => eq φ m))⟩
  · exact Wc.isClosed.mem_of_tendsto (L.width hp) (high.mono fun φ m => w φ m)
  intro A a
  exact L.hom (high.mono fun φ m => emb φ m A a)

theorem hasPhase (ne : p.Nonempty) (C : Room k (p : Set I)) :
    ∃ φ : Profile k I, C.profile ≤ φ ∧ φ.Phase p := by
  let K := scene {C.width p} (∅ : Set (Room k (p : Set I)))
  have comp : IsCompact K := scene_compact ne isCompact_singleton ∅
  have ex : ∃ φ, C.profile ≤ φ ∧ Maximal (fun φ => φ ∈ K) φ := by
    refine zorn_le_nonempty₀ K ?_ _ ⟨C, rfl, by simp, rfl⟩
    intro c sub chain x hx
    have : Nonempty c := ⟨⟨x, hx⟩⟩
    obtain ⟨φ, m, g⟩ := comp.inter_iInter_nonempty (fun i : c => Set.Ici i.val)
      (fun _ => isClosed_Ici) (by
        intro F
        obtain ⟨j, le⟩ := chain.directedOn.directed_val.finset_le F
        exact ⟨j.val, sub j.property, Set.mem_iInter₂.mpr le⟩)
    exact ⟨φ, m, fun y hy => Set.mem_iInter.mp g ⟨y, hy⟩⟩
  obtain ⟨φ, le, ⟨D, -, -, rfl⟩, h⟩ := ex
  refine ⟨_, le, ⟨D, rfl⟩, ?_⟩
  rintro _ ⟨E, rfl⟩ ge
  exact h ⟨E, (width_of_le (le.trans ge) subset_rfl).symm, by simp, rfl⟩ ge

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
