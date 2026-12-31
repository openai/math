module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Lift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading

/-!
# Supremal interpretation of Full
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter Narrow

namespace Ferry

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable [Process] [Helpers]
variable {A : Family p N κ} {w : A.World} {X : Raw p Ls} {x : Book N} {b : ℝ}

theorem full_of_has (h : w.Open X) (k : w.Has (A.full x X b)) : w.Full x X b :=
  Family.World.full_back h (k.future.mono fun _ k r => World.Has.full (k r))

theorem full_iff_le_sup (h : w.Open X) :
    w.Full x X b ↔ (b : EReal) ≤ ⨆ c : ℝ, ⨆ _ : w.Has (A.full x X c), (c : EReal) := by
  constructor
  · intro k
    by_contra! l
    obtain ⟨c, hc, l⟩ := EReal.exists_between_coe_real l
    exact hc.not_ge (le_iSup₂_of_le c (k _ (by exact_mod_cast l)) le_rfl)
  · intro k a ha
    obtain ⟨c, hc⟩ := lt_iSup_iff.mp (lt_of_lt_of_le (EReal.coe_lt_coe ha) k)
    obtain ⟨kc, l⟩ := lt_iSup_iff.mp hc
    exact full_of_has h kc _ (by exact_mod_cast l)

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
