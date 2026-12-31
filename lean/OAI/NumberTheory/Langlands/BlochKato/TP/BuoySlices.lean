module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Buoy

/-!
# Pixel: buoy pole representative

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Pixel Studio Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Studio.Slices

@[scoped ultra_rule] lemma reel_buoy (x : Buoy I K) :
    x.pole = reel x.draw_pole := rfl

end Studio.Slices

open scoped Studio.Slices

lemma Pixel.Buoy.pole_nonneg (x : Buoy I K) : 0 ≤ x.pole := by
  ultra with n i
  exact (Pole.anchor_nonneg _).mpr (x.nonneg n i)

lemma Pixel.Buoy.pin_apart (x : Buoy I K) {p : HP I K} (h : p.IsPin) :
    x.pole ⊓ p = 0 := by
  ultra [h] with n hn i
  obtain ⟨h,e⟩ := hn i
  refine Prod.ext (inf_eq_left.mpr h.1) ?_
  rw [Prod.snd_inf,e,Pole.anchor_snd]
  exact inf_eq_right.mpr (x.nonneg n i)

end OAI.NumberTheory.Langlands.BlochKato.TP

