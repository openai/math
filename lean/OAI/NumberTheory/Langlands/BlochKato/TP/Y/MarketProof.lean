module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Center
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lintel.Ribbon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Market

/-!
# The packing market is open
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad
open Cap hiding Cost

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] [B.Scalar]
variable [SMulCommClass K0 E.R R] [Quartic] [Package] [RadAPI]
variable (M : ℕ) [NeZero M]

theorem get_market (pack : Pack.Statement) (h : Excellent A w B E) :
    Market A w B E M (fun S => S.Sound E) where
  radius := center pack h
  unary := get_unary M pack h
  ward := get_ward M pack h
  seam ne _ _ apart unit nn := Lintel.get_seam pack h ⟨_, _, _, _, _⟩ ne apart unit nn

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
