module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Resonance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Act
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Radius

/-!
# Unary CRT and radius API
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

/-- Unary assembly at critical width. The pieces are pairwise
disjoint. Each may use its own enlargement, even charging other pieces. -/
def Unary : Prop :=
  ∀ (x : ℕ) (d : Cost P) {ι : Type} [Fintype ι] (p : ι → P),
    (∀ i, 0 ≤ p i) → Pairwise (fun i j => p i ⊓ p j = 0) →
    A.width (∑ i, p i) = A.wide w (.inl x) d →
    ∀ {H r : ℝ}, 1 < H → 0 < r →
    ∀ {y}, y ∈ B.pulse (J M) d →
    (∀ i, ∃ e, 0 ≤ e ∧ p i ⊓ e = 0 ∧
      ∃ z, B.Gauge (d + poi x e) r z ∧
        y - z ∈ B.pulse (J M) (d + poi x e - poi x (p i))) →
    E.Force (32 * A.vol w d / H) (fun g => B.Gauge d (100 * H * r) (g • y))

structure CoreRadius (C : ℝ) : Prop where
  one_le : 1 ≤ C
  unary : Unary A w B E M
  gauge (d) (z : ℕ) (hz : A.wide w (.inl z) d = 1)
    (W : Submodule E.R (Pulse B (J M))) (hw : W.toAddSubgroup = B.pulse (J M) d) :
    Scale.Radius E M (A.vol w d) C (fun r => {x : W | B.Gauge d r x.1})
  bounded (d) (W : Submodule E.R (Pulse B (ZMod M))) (hw : W.toAddSubgroup = B.pulse (ZMod M) d) :
    Scale.Radius E M (A.vol w d) C (fun r => {x : W | B.Bounded d r x.1})

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
