module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pole.Basic
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Width and reference for the pole type `Pole`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

namespace Chart

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Pole chart with reference at the infinite-place pin. -/
def little : Chart (Pole K) where
  width := Pole.width
  mono := Pole.width_mono
  H := Pole.pin K Pin.H
  width_H := by rw [Pole.width_pin, Pin.width_H]

theorem little_width : (little K).width = Pole.width := rfl

theorem little_H : (little K).H = Pole.pin K Pin.H := rfl

theorem little_H_nonneg : 0 ≤ (little K).H :=
  (Pole.pin_nonneg _).mpr Pin.H_nonneg

theorem pin_spots {v w : Place ℚ} (ne : v ≠ w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • Pole.pin K (Pin.base v)) ⊓ (b • Pole.pin K (Pin.base w)) = 0 := by
  rw [← map_smul, ← map_smul, ← Pole.pin_inf]
  suffices h : a • Pin.base v ⊓ b • Pin.base w = 0 by rw [h, map_zero]
  refine Voice.ext fun x => ?_
  by_cases q : x.rational = v
  · simp [q, ne, ha]
  · by_cases r : x.rational = w
    · simp [r, ne.symm, hb]
    · simp [q, r]

theorem little_twins (r : ℝ) (hr : 0 ≤ r) :
    ∃ e e' : Pole K, e ⊓ e' = 0 ∧ (little K).width e = r ∧ (little K).width e' = r := by
  obtain ⟨v, w, ne⟩ := exists_pair_ne (Place ℚ)
  refine ⟨_, _, pin_spots K ne hr hr, ?_, ?_⟩ <;> simp [little_width]

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
