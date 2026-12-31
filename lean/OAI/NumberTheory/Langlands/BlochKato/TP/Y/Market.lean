module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CatalystInput.Catalyst
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.SeamWard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rays

/-!
# Y packing law (excluding MUL masks)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (A : Chart P) (w : Widths) (B : Budget R (Cost P))
variable [Quartic] [Package]
variable (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E]
variable [Label.Stage E B.Trunc] [Color.Safe E B.quiet]
variable (M : ℕ)

/-- Consumer-facing statement; the last parameter is to be the
RAD soundness predicate. -/
structure Market (sound : Shape B ℝ → Prop) : Prop where
  radius {C} : CatalystInput A w B E M C → CoreRadius A w B E M (2 * C + 400 : ℝ)
  unary : Unary A w B E M
  ward : UnaryWard A w B E M
  seam {x y : ℕ} {p a : P} {h : ℝ} {S : Shape B ℝ} :
    x ≠ y → 0 ≤ p → 0 ≤ a → p ⊓ a = 0 → A.width a = 1 →
    0 ≤ h → sound S →
    (∀ I : Band, I.Pos → Vertical A w x y p a h (B.ray I) (S.cone I)) →
    Vertical A w x y p a h (B.pulse (J M)) (S.pulse (J M)) →
    SeamWard A w B E M x y p a h S

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
