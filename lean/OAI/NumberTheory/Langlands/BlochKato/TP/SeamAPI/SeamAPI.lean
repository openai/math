module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Input
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle

/-!
# Seam transfer interface
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal
open Pad

class SeamAPI : Prop where
  gallery {P D R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [CommRing R] [IsReduced R]
    [AddCommMonoid D] [Module ℝ≥0 D]
    {c : Catalog D P} {A : Chart P} {w : Widths}
    {B : Budget R (Cost P)} {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E] :
    Excellent A w B E → c.Triangular → c.width = A.width → c.Panes A w B E →
      c.Gallery A w B E

end OAI.NumberTheory.Langlands.BlochKato.TP
