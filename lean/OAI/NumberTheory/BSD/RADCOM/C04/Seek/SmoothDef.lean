module
public import Mathlib.Analysis.Complex.Exponential
/-! # Discrete reverse-integral smoothing operator -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

def sweep (b : ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∑ l ∈ Finset.range (b^2), f (z + ((l:ℝ)+1)/b)) / b

def smooth (b : ℕ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0 => id
  | d+1 => sweep b ∘ smooth b d

/-- Upper price inequality for a sequence of functions indexed by a filter. -/
def Offer {ι : Type*} (l : Filter ι) (d : ℕ) (r : ι → ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ z, ∀ ε > (0 : ℝ), ∀ᶠ b in Filter.atTop, ∀ᶠ i in l,
    smooth b d (r i) z ≤ Real.exp (-z) * p + ε

end OAI.NumberTheory.BSD.RADCOM.Find
