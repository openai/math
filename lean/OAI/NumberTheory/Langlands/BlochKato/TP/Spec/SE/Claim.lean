module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Gap

/-!
# Spectral test implication expected after homogenization

Fix a notion Good of admissible operator rings, and finite nonempty axis set ι.
Claim: certificates at arbitrarily fine scales for equations E, boxes B, built
with Good rings, imply the vanishing-test property.

See Synthetic I reference §48 for background.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


variable {ι T : Type} {B : T → ι → ℝ × ℝ}

namespace Cert

variable {wide : Set T} {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    (c : Cert B wide K C L N δ A Atom)

/-- Formal numerator polynomial. -/
def numerator (q : Word T) : Poly (Exp ι) (Extras Atom wide) :=
  Word.numer (denom K N) c.letter q

def Works (q : Word T) : Prop :=
  c.numerator q ∈ c.certified ∨
  (Poly.expand c.g (c.numerator q) = 0 ∧ ∀ t ∈ q.vars, c.safe t)

end Cert

/-- Test claim for this collection of axes. -/
def TestClaim (Good : (A : Type) → [Ring A] → Prop) (ι : Type) [Fintype ι] : Prop :=
  ∀ {T : Type} {B : T → ι → ℝ × ℝ} {E : Set (Word T)}
    (wide : Set T) (_ : wide.Finite) (K C : ℕ),
    (∀ δ : ℝ, 0 < δ → ∀ L₀ : ℕ,
      ∃ (L N : ℕ), L₀ ≤ L ∧ L^100 ≤ N ∧
      ∃ (A Atom : Type) (_ : Ring A) (_ : Finite Atom),
        Good A ∧ ∃ c : Cert B wide K C L N δ A Atom, ∀ q ∈ E, c.Works q) →
    HasSpectralTests B E

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
