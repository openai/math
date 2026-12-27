module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.DisplayImpl.DisplayImpl

/-!
# Ordinary section scores realize the reference law
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open SharedCat
namespace Canvas

variable {C : Canvas} {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Pencil}
  [∀ i, (P i).IsArith] {p : Pole} {e : Term (Marker P)}

/-- The normalized calculation; no cofinality required once profile and markers
all descend to the level in question. Stated also with degenerate widths, in
which case both sides vanish. -/
theorem size_eval (a : ι → ℚ) (hp : p.Valid C.F) (he : ∀ m ∈ e.vars, m.AtLevel C.F)
    (t : ℝ) :
    size ((e.eval (C.mark P a p)).level t) =
      volume a / C.c * reference C.u P a p.width e t := by
  exact DisplayImpl.size_eval a hp he t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
