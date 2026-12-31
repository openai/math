module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.FormsComponent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Gauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
public import OAI.NumberTheory.Langlands.FundamentalCurve.FppfClosed

/-!
# Mask continuity API
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Sites

variable {k : Type} [Field k] {A : CommAlgCat.{0} k}

/-- Infinitely many loci have readable windows. -/
def Component.Rises (c : Component A) (r : Gauge A) : Prop :=
  {i | ∃ u : A, c.locus i ≤ PrimeSpectrum.basicOpen u ∧ Dawn r u}.Infinite

/-- Mask continuity criterion on clocks of prescribed component. -/
class ClockRead (k : Type) [Field k] : Prop where
  continuous {A : CommAlgCat.{0} k}
    (hc : FppfClosed A) {r : Gauge A} (hr : r.Strong)
    {c : Component A} (hd : c.Rises r)
    (f : A) {x : Clock (away A f)} (hx : x.component = c.map (toAway A f)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ →
      ∃ (a : A) (n : ℕ), x.mask s * toAway A f (f^n) = toAway A f a ∧ r a ≤ ε

namespace Component

export ClockRead (continuous)
