module

public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.AdeleBoxBound

/-!
# Large adelic boxes (closure)
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


theorem boxBound : AdeleBoxBound where
  bound K _ _ := by
    obtain ⟨C,hC⟩ := Place.exists_box_bound K
    refine ⟨C,fun r hr hf hh ↦ ?_⟩
    obtain ⟨a,b⟩ := hC r hr hf hh
    refine ⟨fun y h ↦ ?_,a⟩
    obtain ⟨x,hx⟩ := b y (h.mono fun v hv ↦ by
      cases v with
      | finite u => exact (Place.mem_finite_ring u _).mpr hv
      | infinite u => rw [Place.infinite_ring]; trivial)
    exact ⟨x,fun v ↦ by rw [norm_sub_rev]; exact hx v⟩

end OAI.NumberTheory.Langlands
