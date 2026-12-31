module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Mark

/-!
# Interpolation hypothesis for a homogeneous packing problem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Mark

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {ι κ : Type}

/-- Interpolation table, for homogeneous spaces in a unilateral packing
(middle shape flat). -/
structure Table (W : Cost P → Submodule E.R G) (d : Cost P) (D : ι → Set (Cost P))
    (L : Mark (Cost P) (Submodule E.R G))
    (T : ι → κ → Mark (Cost P) (Submodule E.R G)) : Prop where
  /-- Interpolate arbitrarily close to full score in all right tests. -/
  play (x : ι → G) (hx : ∀ i, x i ∈ widen (D i) W)
      {r : ℝ} (hr : r < 1) :
    ∃ y ∈ L d 1, ∀ i k, x i - y ∈ (T i k).far (D i) r
  /-- Sharp length estimate for packets in the left budget matching zero. -/
  width (K : Submodule E.R G) (left : K ≤ L d 1)
      {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
      (right : ∀ i k, K ≤ (T i k).far (D i) (1 - δ)) :
    size E K ≤ δ * size E (W d)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
