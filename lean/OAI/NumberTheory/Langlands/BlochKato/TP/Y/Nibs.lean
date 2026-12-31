module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Runway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Coin arithmetic
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]

variable (K) in
abbrev nib (v : Place ℚ) := Pole.pin K (Pin.base v)

variable (K) in
lemma nib_nonneg (v) : 0 ≤ nib K v := by
  simp [nib, Pin.base_nonneg]

variable {v : Place ℚ} {h : ℝ}

lemma coin_eq : coin K v h = h • nib K v := map_smul ..

lemma coin_nonneg (hh : 0 ≤ h) : 0 ≤ coin K v h :=
  by rw [coin_eq]; exact smul_nonneg hh (nib_nonneg ..)

lemma smul_coin (s : ℝ) : s • coin K v h = coin K v (s * h) := by
  rw [coin_eq, coin_eq, smul_smul]

lemma coin_width : Pole.width (coin K v h) = h := by
  rw [coin_eq, map_smul]
  simp [nib]

lemma coin_apart (hh : 0 ≤ h) (u : Pole K) (hu : Apart (nib K v) u) :
    Apart (coin K v h) u := by
  rw [coin_eq]
  exact (hu.symm.smul hh).symm

lemma fresh_room {A : Chart (Pole K)} (w : A.width = Pole.width)
    (p : Pole K) (hp : 0 ≤ p) : ∃ a, Room A p a := by
  obtain ⟨v, hv⟩ := (Pin.finite p.1).exists
  refine ⟨nib K v, Prod.ext ?_ (inf_eq_right.mpr hp.2), by simp [w, nib]⟩
  change p.1 ⊓ Pin.base v = 0
  ext x
  have hx : 0 ≤ p.1 x := hp.1 x
  simp only [Voice.inf_apply, Voice.zero_apply, Pin.base_apply]
  split
  · simp [hv x ‹_›]
  · exact inf_eq_right.mpr hx

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
