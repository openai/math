module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Ordinary
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Solar modification

Actual lattice modification along any bounded score with nonnegative unit.
When all level cuts are actual, realizes the true solar image. A useful
algebraic viewpoint is its universal description, avoiding explicit grids or
approximations.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam.Model

variable {D : DivSys} {F : Fam D}

open Classical in
/-- Modify a model, along score X in d units. -/
def paint (M : F.Model) (d : D) (X : Score F.Generic) : F.Model :=
  let a := ⨆ t : ℝ, (twist (t • d) M).val ⊓ F.rep (X.ge t)
  if h : F.Small a ∧ F.Large a then of a h.1 h.2 else M

end Fam.Model

end OAI.NumberTheory.Langlands.BlochKato.Section
