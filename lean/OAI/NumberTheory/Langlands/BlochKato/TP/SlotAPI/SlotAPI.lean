module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Show
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Panels.Input
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Twins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle

/-!
# Wall-slot transfer interface
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Code Pad
open scoped NNReal

class SlotAPI [Division] [TorsionData] [Phases] : Prop where
  exhibit {P D V R : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
    [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
    [CommRing R] [IsReduced R] [Algebra K0 R] [AddCommGroup V]
    [AddCommMonoid D] [Module ℝ≥0 D]
    {c : Catalog D P} {μ : Slot.Mix D V} {A : Chart P} {w : Widths}
    {B : Budget R (Cost P)} {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
    {h : V → ℝ} {m : ℕ → V → Mark R} :
    Excellent A w B E → 0 ≤ A.H → A.Twins → (∀ u, 0 ≤ h u) →
    Scroll A B E h m → c.width = A.width → c.Triangular → c.Panels A w B E h m μ →
      Slot.Show A w c μ B E h m

end OAI.NumberTheory.Langlands.BlochKato.TP
