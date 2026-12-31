module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Tick

/-!
# `keys`: integer Fourier modes at a tick

Use `sum_keys` for the switch between modes (plots) and
tones (formal series).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Band

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Admitted keys = harmonics at this tick. -/
def keys (e : Tick) : Finset ℤ := e.tones.image Tone.k

lemma mem_keys {e : Tick} {r : ℤ} : r ∈ keys e ↔ Tone.Admits e.n r := by
  simp only [keys, Finset.mem_image, Tick.mem_tones]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact a.admits
  · exact fun h => ⟨Tone.ofNK e.n r e.δ, Tick.ext (Tone.n_ofNK h _) rfl, Tone.k_ofNK h _⟩

lemma sum_keys {E : Type} [AddCommMonoid E] (e : Tick) {f : Tone → E} (g : ℤ → E)
    (h : ∀ i : Tone, i.tick = e → g i.k = f i) :
    ∑ r ∈ keys e, g r = ∑ i ∈ e.tones, f i := by
  rw [keys, Finset.sum_image]
  · exact Finset.sum_congr rfl fun i hi => h i (Tick.mem_tones.mp hi)
  · exact fun _ ha _ hb => Tone.ext_tick ((Tick.mem_tones.mp ha).trans (Tick.mem_tones.mp hb).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Band
