module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Jet recovery of each pin, available down a finite field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Filter

class RampAPI : Prop where
  /-- A pin-free dial approximating a pin from below, uniformly in tells-realizations.
  The field bound, expression and d₁ accuracy can all be chosen independently
  of width (up to a specified width bound). -/
  exists_ramp {μ : Type} [Finite μ] [Nonempty μ] (a : μ → ℝ)
    (ha : ∀ i, 0 < a i) (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = a i)
    (d : Pin) (hd : 0 < d) (W ε : ℝ) (hε : 0 < ε) :
    ∃ X : Dial μ, X.Bare ∧
      ∀ᶠ (F : GField) in atTop, d.Through F ∧ X.Over F ∧
        ∀ {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
          {u : Ultrafilter ℕ}, (u : Filter ℕ) ≤ atTop →
          ∀ {w r : ℝ}, 0 ≤ r → ∀ {c : Cartridge μ L}, c.TellsFor u F w a r →
            Score.constant (-ε) ≤ c.eval X ∧ c.eval X ≤ c.pin d ∧
              (w ≤ W → (c.eval X).d1 (c.pin d) ≤ ε * r)

export RampAPI (exists_ramp)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
