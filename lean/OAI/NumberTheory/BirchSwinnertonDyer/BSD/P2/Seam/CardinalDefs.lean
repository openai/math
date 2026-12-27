module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Common P1

namespace Seam

/-- Packet supported on the conjugate pair. -/
def IsCardinal (p : Seam) (F : Level) (r : Irr F.G) (v : ℝ) : Prop :=
  ∀ s y, mult s y ≠ 0 → (s, y) ≠ (r, v) → (s, y) ≠ (star r, -v) → p.fourier F s y = 0

open Classical in
/-- Packet supported on the conjugate pair; at either partner (if in the spectrum)
the matrix is a positive scalar with Hilbert--Schmidt norm 1, or √2 for a singleton orbit. -/
def IsCardinalNormalized (p : Seam) (F : Level) (r : Irr F.G) (v : ℝ) : Prop :=
  ∀ (s : Irr F.G) (y : ℝ), mult s y ≠ 0 → p.fourier F s y =
    if (s, y) = (r, v) ∨ (s, y) = (star r, -v) then
      ((if (star r, -v) = (r, v) then √2 else 1) / √r.d : ℝ) • 1
    else 0

theorem IsCardinalNormalized.isCardinal {p : Seam} {F : Level} {r : Irr F.G} {v : ℝ}
    (h : p.IsCardinalNormalized F r v) : p.IsCardinal F r v := by
  intro s y hy hy₁ hy₂
  rw [h s y hy, _root_.ite_eq_right (not_or.mpr ⟨hy₁, hy₂⟩)]

end Seam
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
