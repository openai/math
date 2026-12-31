module

public import OAI.NumberTheory.Langlands.BlochKato.Price.DualityAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.InflateAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceDuplicate
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire
import OAI.NumberTheory.Langlands.BlochKato.Price.Hom
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.PullZero
import OAI.NumberTheory.Langlands.BlochKato.Price.Attach

/-!
# Trivial profiles at points; inflation and duplication
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}
variable [DualityAPI]

private theorem point_cut (C : Room k s) (D : Room k t) {a} (ha : a ∈ s) (hb : a ∈ t) :
    C.profile.cut {a} = D.profile.cut {a} := by
  ext u
  by_cases hu : u.On {a}
  swap
  · rw [Profile.cut_missing hu, Profile.cut_missing hu]
  rw [Profile.cut_of hu, Profile.cut_of hu]
  have zc := C.width_singleton ha
  have zd := D.width_singleton hb
  exact DualityAPI.zero C D ⟨by simp, by simpa⟩ ⟨by simp, by simpa⟩ zc zd (by simpa)

private theorem point_match [HomeAPI] (C : Room k s) (D : Room k t)
    {a} (e : s ∩ t = {a}) : C.Match D := by
  have h : a ∈ s ∩ t := by rw [e]; rfl
  obtain ⟨φ, phase, left⟩ := HomeAPI.home C
    (show Active s {a} from ⟨by simp, by simpa using h.1⟩)
  rw [Finset.coe_singleton] at phase left
  refine Room.Match.of_common (φ := φ) ?_ ?_ ?_
  · rw [e]; exact phase.realized
  · rwa [e]
  · rwa [e, ← point_cut C D h.1 h.2]

theorem deriveInflate [HomeAPI] [GlueAPI] : InflateAPI where
  inflate {k I} _ _ s t C hs sub := by
    obtain ⟨a, ha⟩ := hs
    let u := insert a (t \ s)
    have eq : t = s ∪ u := by unfold u; grind
    have one : s ∩ u = {a} := by unfold u; grind
    obtain ⟨D, -⟩ := DualityAPI.room k u
    obtain ⟨E, l, -⟩ := GlueAPI.glue (by rw [one]; simp) (point_match C D one)
    rw [eq]
    exact ⟨E, l⟩

theorem deriveDuplicate [PhaseAPI] : DuplicateAPI where
  geometry h := by
    obtain ⟨C, -, rfl⟩ := PhaseAPI.realize h
    exact C.profile_geometry
  zero h _ _ hf hg eq := by
    obtain ⟨C, -, rfl⟩ := PhaseAPI.realize h
    exact C.profile_zero_move hf hg eq
  point {k I} _ _ a := by
    obtain ⟨C, -⟩ := DualityAPI.room k ({a} : Set I)
    obtain ⟨D, perf, -⟩ := PhaseAPI.perfect C (by simp)
    refine ⟨_, perf.space, fun _ h => ?_⟩
    obtain ⟨E, -, rfl⟩ := PhaseAPI.realize h
    simpa only [E.profile_cut, D.profile_cut] using point_cut E D (a := a) rfl rfl
  double {k I} _ _ a b := by
    obtain ⟨C, zero, -⟩ := DualityAPI.room k ({a, b} : Set I)
    obtain ⟨D, perf, F, -⟩ := PhaseAPI.perfect C (by simp)
    refine ⟨_, perf.space, ?_⟩
    have sub : (↑({a, b} : Finset I) : Set I) ⊆ {a, b} := by simp
    rw [Profile.dist, D.profile_width sub, F.width sub]
    exact zero _ ⟨by simp, sub⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
