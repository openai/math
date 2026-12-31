module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Region
public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.BlochKato.Price.Cut

/-!
# Locality of perfect rooms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}

namespace Room

/-- If witnesses for patch tests are present on those patches, agreement of
profiles on any restriction (no phase result needed). -/
theorem Perfect.locality {C : Room k s} (perf : C.Perfect)
    (sub : t ⊆ s) (hne : t.Nonempty) :
    (C.restrict sub).profile = C.profile.cut t := by
  let D := C.restrict sub
  let F : D.Hom C := C.restrictHom sub
  refine le_antisymm (Profile.le_cut D.profile_cut F.pass.dominates) ?_
  intro u
  by_cases hu : u.On t
  swap
  · rw [Profile.cut_missing hu]
    exact D.profile_nn u
  rw [Profile.cut_of hu]
  by_cases zero : u.Q = 0
  · rw [C.profile_zero_Q zero]
    exact D.profile_nn u
  obtain ⟨p, act, on⟩ := hu.exists_active hne
  obtain ⟨z, hz, hQ, hP⟩ := perf.attains ⟨act.1, act.2.trans sub⟩ on zero
  let w (n) : D.V := ⟨z n, (hz n).mono act.2⟩
  have eq : D.ratio u w = C.profile u := by
    have wz : (fun n => F.map (w n)) = z := rfl
    rw [ratio, ← F.eval_price hu.1, ← F.eval_price hu.2, wz, hP, hQ, div_one]
  exact eq ▸ D.ratio_le_profile hu w

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
