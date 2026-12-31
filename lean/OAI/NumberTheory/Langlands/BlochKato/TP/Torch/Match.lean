module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Bill

/-!
# Abstract-cut / literal matches

For an interpreting cartridge, the matching condition will allow us to
transfer tests beyond individual dials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter

namespace Cartridge

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- A target cut matches a family of words if both are approximated
by the *same* fixed dial level, to arbitrary precision. The field
ranges through all sufficiently large finite levels. -/
structure Match (C : Cartridge μ L) (u : Ultrafilter ℕ) (p : Pin)
    (a : μ → ℝ) (c : ℝ) (x : L) (X : GField → Word μ u) : Prop where
  legal : ∀ᶠ F in atTop, Legal (X F)
  approx : ∀ ε : ℝ, 0 < ε → ∃ (d : Dial μ) (t : ℝ),
    rdist x ((C.eval d).ge t) ≤ ε ∧
    ∀ᶠ F in atTop, c * distW F (X F) (d.lit u F p a t) ≤ ε

end Cartridge

/-- A rail: dial with affine threshold function (slope of either sign). -/
structure Rail (μ : Type) where
  dial : Dial μ
  base : ℝ
  slope : ℝ

def Rail.level {μ} (r : Rail μ) (s : ℝ) := r.base + s * r.slope


end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
