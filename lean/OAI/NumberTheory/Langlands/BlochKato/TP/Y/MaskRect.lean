module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.CoreRadius

/-!
# Gauge bound on arbitrary rectangular cell assembly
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

/-- Assembly in two unary cuts, from inputs even unrelated as
the cell varies. Used for Stitching in MUL. -/
def MaskRect : Prop :=
  ∀ (x y : ℕ) (d : Cost P), x ≠ y →
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → P) (q : κ → P) (a b : P),
    (∀ i, 0 ≤ p i) → Pairwise (fun i j => p i ⊓ p j = 0) →
    (∀ i, 0 ≤ q i) → Pairwise (fun i j => q i ⊓ q j = 0) →
    A.width (∑ i, p i) = A.wide w (.inl x) d →
    A.width (∑ i, q i) = A.wide w (.inl y) d →
    0 ≤ a → A.width a = 1 → (∑ i, p i) ⊓ a = 0 →
    0 ≤ b → A.width b = 1 → (∑ i, q i) ⊓ b = 0 →
    ∀ {H r : ℝ}, 1 < H → 0 < r →
    ∀ z : ι → κ → Pulse B (J M), (∀ i j, B.Gauge d r (z i j)) →
      ∃ out ∈ B.pulse (J M) d,
        (∀ i j, out - z i j ∈
          B.pulse (J M) (d - poi x (p i)) ⊔ B.pulse (J M) (d - poi y (q j))) ∧
        E.Force (1000 * A.vol w d / H)
          (fun g => B.Gauge d ((100 * H) ^ 3 * (r / 2)) (g • out))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
