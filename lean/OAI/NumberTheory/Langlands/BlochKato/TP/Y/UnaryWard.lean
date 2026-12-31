module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CoreRadius
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Spare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Rate

/-!
# Unary defect extraction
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

/-- Unary extraction. Charge per unit critical volume. -/
def UnaryWard : Prop :=
  ∀ (x z : ℕ), x ≠ z →
  ∀ (d : Cost P) (l l' : P), Spare A w d z l l' →
  ∀ (p a : P), 0 ≤ p → 0 ≤ a → p ⊓ a = 0 → A.width p = A.wide w (.inl x) d →
  ∀ (H r : ℝ), 1 < H → 0 < r →
  ∀ (y : Pulse B (J M)), y ∈ B.pulse (J M) d →
    (Shape.unary B (poi x p)).Discount d (poi z l) (poi x a) ((r / M)^2) y 0 →
    E.Force (192 * A.vol w d / H) (fun g => B.Gauge d (100 * H * (100 * H * r)) (g • y))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
