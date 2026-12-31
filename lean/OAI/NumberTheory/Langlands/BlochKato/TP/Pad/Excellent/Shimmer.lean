module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent
import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps

/-!
# Lift criterion wrapper (avoids costly eta when composing implicit lemmas)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [CommRing R]

theorem Excellent.shimmers {A : Chart P} {w : Widths}
    {B : Budget R (Cost P)} {E : Point} [Module E.R R]
    (hx : Excellent A w B E) : B.Shimmers :=
  @Budget.Luminous.shimmers R _ (Cost P) _ _ _ _ _ B
    (@Excellent.luminous P _ _ _ A w R _ B E _ hx)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
