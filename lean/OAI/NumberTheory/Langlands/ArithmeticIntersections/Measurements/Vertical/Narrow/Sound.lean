module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.Model

/-!
# Narrow assembly API

In addition to the hypotheses for spectral assembly, we pin
valuation to the full robust requests, and distinguish degenerate
prices. With `Assembly.Theorem`, get models in the narrow data
and hence spectra `Assembly.Model.spectrum`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

/-- Narrow assembly input laws. -/
class Sound (A : Family p N κ) : Prop where
  law : Assembly.Law A.data
  /-- For a syntactically live signal, usability and valuation
  threshold correspond exactly to full requests. -/
  val_iff {w : A.World} {t X} (hx : w.LiveAt t X) (b) :
    w.Val t X b ↔ w.Full (0, t) X b
  active_iff (w : A.World) : w.Active ↔ A.data.Proper w
  normalized {u v : A.World} {b : ℝ} (h : u.Cost v b) :
    ∃ c : Ω → ℝ, ∀ z : ℝ, b < z → ∀ᶠ n in A.U, ∀ i,
      Band (A.policy n i) (A.pins n) (u.k n) (v.k n) (c n) (c n + z)

attribute [instance] Sound.law

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
