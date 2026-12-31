module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Cornice
public import OAI.NumberTheory.Langlands.BlochKato.Raw.Recognition
import OAI.NumberTheory.Langlands.BlochKato.Raw.Recovery
import OAI.NumberTheory.Langlands.BlochKato.Crossover.Roll
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

/-!
# Joint convolution on product cells; first-moment supplement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

open Section

variable {D : DivSys} (F : Fam D) [F.Sound]

theorem recognition (M : F.Model) : Raw.Recognition M := by
  open scoped Closed in exact Raw.recovery M

/-- Paper 9 sw:S8:tensor (two-variable part), sw:B:convolution.
For F as in our Studio construction.
Read `Sheet` together with the dictionary `Recognition`. -/
theorem product_cells [Scene F] (hs : F.Swept) (hl : F.Localized) :
    Raw.Recognition F.free ∧ Sheet F := by
  refine ⟨recognition F _, ?_⟩
  open scoped Closed in exact (roll F hs hl).1

/-- Also rank/degree and call upper bound for good-cuts grids.
Completed degrees. -/
theorem cornice [Scene F] (hs : F.Swept) (hl : F.Localized) :
    F.Eaves := by
  open scoped Closed in exact (roll F hs hl).2

end OAI.NumberTheory.Langlands.BlochKato.Crossover
