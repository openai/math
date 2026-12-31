module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheet
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Slice

/-!
# From frequent flush vanishing to blindness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid

open Studio Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E} {d : Desk K}

theorem of_frequent (h : d.Valid) (e : D.b = d.b) (he : B.Endorsed T)
    (x : ℕ) (z : ∀ k, B.Plot T (d.page x k))
    (co : ∀ ⦃i j⦄, i ≤ j → d.snipper (B.cut T) x i j (z j) = z i)
    (fr : ∃ᶠ t in atTop, ∃ k, d.flush x t ≤ d.run k ∧
      d.slicer (B.cut T) x (d.flush x t) (d.run k) (z k) = 0)
    ⦃t : ℝ⦄ (ht : d.width x ≤ t) ⦃k⦄ (le : d.flush x t ≤ d.run k) :
    d.slicer (B.cut T) x (d.flush x t) (d.run k) (z k) = 0 := by
  obtain ⟨t',⟨k', le', zero⟩, tt⟩ := (fr.and_eventually (eventually_ge_atTop t)).exists
  have expand {u : Pole K} (hu : d.Nice u) {i} (hui : u ≤ d.run i) {j} (hij : i ≤ j) :
      d.slicer (B.cut T) x u (d.run i) (z i) =
        d.slicer (B.cut T) x u (d.run j) (z j) := by
    rw [← co hij]
    exact h.slicer_trans e he x hu (d.nice_run i) hui (d.run_mono hij) _
  have n := h.nice_flush ht
  have n' := h.nice_flush (ht.trans tt)
  have z' := (expand n' le' (le_max_right k k')).symm.trans zero
  refine (expand n le (le_max_left k k')).trans ?_
  refine (h.slicer_trans e he x n n' (d.flush_mono x tt)
    (le'.trans (d.run_mono (le_max_right k _))) _).symm.trans ?_
  rw [z', map_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid
