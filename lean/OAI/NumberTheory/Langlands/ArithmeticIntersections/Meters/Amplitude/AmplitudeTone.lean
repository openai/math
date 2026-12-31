module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeLetters

/-!
# The one-lane F reading
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable (e : Epoch p N)

/-- Record at zero and heat, administer test. -/
def one (y : ℕ → Measurements.Reading p X) (a b : ℝ) (σ : Rise) (m h : ℝ) :
    e.Clip (fun _ => X) :=
  fun s => putRead (e.c s) e.ap (y s) σ a b 0 m h

/-- Raw F reading energies, first as a `Letters` conclusion to feed `Lineup.letters`.
Together they mean normalized price at each J has limit
rate * `energy` / (2J); valuation 0; dist² = rate * `energy`; Gaussian.
With chart and correction exactly as specified. -/
def Tone (y : ℕ → Measurements.Reading p X) (a b wt : ℝ) :=
  ∀ (σ τ : Rise) (m h m' h' : ℝ), 0 ≤ m → 0 ≤ h → 0 ≤ m' → 0 ≤ h' →
    Letters (one e y a b σ m h) (one e y a b τ m' h')
      (cost a b (log (Nat.card X)) 0 wt σ (mode m h))
      (cost a b (log (Nat.card X)) 0 wt τ (mode m' h'))
      (energy a b (log (Nat.card X)) 0 wt σ τ (mode m h) (mode m' h'))

variable [TestAPI] [Pricing] [Nonempty X]

lemma tone (b : Beam p X Unit) : Tone e b.read b.t.a b.t.b b.weight := by
  intro σ τ m h n j hm hh hn hj
  have t := letters b e σ τ (ok_mode hm hh) (ok_mode hn hj)
  rw [← sound_eq,← sound_eq] at t
  simpa only [Nat.card_unique,Nat.cast_one,log_one] using! t

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
