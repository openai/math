module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.UnaryWard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Joint

/-!
# Mixed defect extraction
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

/-- Extraction across root pin and seam. Output in critical
width rectangle matches to all joint depths of sum < 3/4
(after enlargement) and has low radius at critical entropy price.
-/
def SeamWard (x y : ℕ) (p a : P) (height : ℝ) (S : Shape B ℝ) : Prop :=
  let T := (Shape.unary B (poi x p)).triangle S
  let aux := poi x a + poi y a
  ∀ (z : ℕ), x ≠ z → y ≠ z →
  ∀ (d : Cost P) (l l' : P), Spare A w d z l l' →
    A.wide w (.inl x) d = A.width p → A.wide w (.inl y) d = height →
  ∀ (H r : ℝ), 1 < H → 0 < r →
  ∀ (input : Pulse B (J M)), (∃ t : ℝ, input ∈ B.pulse (J M) (d + t • aux)) →
    T.Discount d (poi z l) aux ((r / M)^2) input 0 →
    ∃ output ∈ B.pulse (J M) d,
      (∃ t : ℝ, output - input ∈ T.pulse (J M) (d + t • aux) (3 / 4)) ∧
      E.Force (192 * A.vol w d / H)
        (fun g => B.Gauge d (400 * H * (100 * H * r)) (g • output))

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
