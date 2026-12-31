module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Hot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill

/-!
# Archimedean collision estimates on any cartridge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Filter

open Classical in
/-- Pin cut at unit level. We extend to zero pin by top. -/
def tag {μ L : Type} [CompleteLattice L] (c : Cartridge μ L) (p : Pin) : L :=
  if 0 < p then (c.pin p).ge 1 else ⊤

class WickAPI : Prop where
  wick {μ : Type} [Finite μ] [Nonempty μ] {a : μ → ℝ}
    (ha : ∀ i, 0 < a i) (hr : ∀ i, ∃ q : ℚ, (q : ℝ) = a i)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {w r : ℝ}
    {clear : L → Prop} {anchor : L → ℝ → Prop}
    {c : Cartridge μ L}
    (unit : r * breadth 0 a = 1)
    (tells : c.Tells u w a r)
    (h_anchor : ∀ k m, anchor k m → c.TellsAt u w a r k m)
    (ctop : clear ⊤) (cinf : ∀ {x y}, clear x → clear y → clear (x ⊓ y))
    (csite : ∀ i x t, clear ((c.site i x).ge t))
    (cpin : ∀ p t, clear ((c.pin p).ge t)) :
    ID.Wick w (tag c) clear anchor

export WickAPI (wick)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
