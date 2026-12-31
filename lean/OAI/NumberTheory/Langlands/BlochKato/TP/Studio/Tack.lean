module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette

/-!
# Placing pins in the palette
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def tack (i : ℕ) : Pin →+o Paint K :=
  ⟨(mark i).comp (Pole.pin K).toAddMonoidHom,
    fun _ _ h => mark_le_mark.mpr ((Pole.pin_le_pin ..).mpr h)⟩

variable (i : ℕ)

lemma tack_eq (p) : tack K i p = mark i (Pole.pin K p) := rfl

@[simp] lemma tack_le_tack {p q} : tack K i p ≤ tack K i q ↔ p ≤ q :=
  mark_le_mark.trans (Pole.pin_le_pin ..)

lemma tack_mono : Monotone (tack K i) :=
  fun _ _ h => (tack_le_tack K i).mpr h

@[simp] lemma tack_nonneg {p} : 0 ≤ tack K i p ↔ 0 ≤ p :=
  mark_nonneg.trans (Pole.pin_nonneg ..)

lemma tack_pos_of_pos {p} (h : 0 < p) : 0 < tack K i p := by
  rw [← map_zero (tack K i), lt_iff_le_not_ge, tack_le_tack, tack_le_tack]
  exact ⟨h.le, h.not_ge⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
