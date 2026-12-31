module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CoreRadius
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Spare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount

/-!
# Spare-axis input for the catalyst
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

/-- Weak passive cap estimate for a pair of blank-base answers. -/
def CatalystInput (C : ℕ) : Prop :=
  ∀ (d) (z : ℕ), A.wide w (.inl z) d = 1 →
    ∃ l l', Spare A w d z l l' ∧
    ∀ (m : ℕ), 2 ≤ m → m ∣ M →
      ∀ (H r : ℝ), 2 ≤ H → 1 ≤ r →
        ∀ (t : Label B.Trunc ℤ), Label.Meas (B.ear d) t → (∀ p, |(t p : ℝ)| ≤ r) →
          ∀ (β : J M),
            E.Force (C * A.vol w d * (1 + Real.log M) / H) (fun g =>
              ∃ c, ∃ y ∈ B.pulse (J M) d, ∃ y' ∈ B.pulse (J M) d,
                (Shape.sharp B).Discount d (poi z l) 0 ((H ^ C * r / m) ^ 2) y c ∧
                (Shape.sharp B).Discount d (poi z l) 0 ((H ^ C * r / m) ^ 2) y' c ∧
                m • (y - y') = m • (g • Color.of B.quiet (t.map (· • β))))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
