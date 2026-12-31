module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Axis
public import OAI.NumberTheory.Langlands.Degree.RegularCut

/-!
# Regular grid endpoints

Regularity will be independent of model and positive polarization,
and imply attainment by an actual representative.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} (F : Fam D)

/-- A grid endpoint, equivalently regular for the sum of the axes. -/
def Regular (x : F.Generic) := ∀ i, (F.free.axis i).Regular x

/-- A grid interval. -/
structure Cell (x y : F.Generic) : Prop where
  le : x ≤ y
  left : F.Regular x
  right : F.Regular y

variable {F} {x y z : F.Generic}

theorem Regular.cell (hx : F.Regular x) (hy : F.Regular y) (h : x ≤ y) : F.Cell x y :=
  ⟨h,hx,hy⟩

theorem Cell.trans (h : F.Cell x y) (k : F.Cell y z) : F.Cell x z :=
  ⟨h.le.trans k.le,h.left,k.right⟩

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
