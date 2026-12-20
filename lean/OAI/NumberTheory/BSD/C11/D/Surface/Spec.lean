module

public import OAI.NumberTheory.BSD.C11.D.Display.Degree
public import OAI.NumberTheory.BSD.C11.D.Surface.Variation

/-!
# Surface variation inequality for display degrees
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C11.D

variable {C : Stage} [C.Full] {V : C.Obj} {ι S : Type} [Fintype ι] [Fintype S]

/-- Total two-direction determinant of the lines, weighted by sector lengths. -/
def Display.determinant (g : Display V ι S) (L : Lines ι S) (x y : ι → ℤ) : ℝ :=
  ∑ s, ((L.q s x : ℝ) * L.q s y -
    (((L.q s (x + y) : ℝ) - L.q s x - L.q s y) / 2)^2) * len (g.sector {s})

class VariationGap : Prop where
  variation {C : Stage} [C.Full] {V : C.Obj} {ι S : Type} [Fintype ι] [Fintype S]
    (g : Display V ι S) {L : Lines ι S} (hL : L.Good) :
    HasVariation (g.degree L) (g.determinant L)

theorem Display.variation [VariationGap] (g : Display V ι S) {L : Lines ι S} (hL : L.Good) :
    HasVariation (g.degree L) (g.determinant L) :=
  VariationGap.variation g hL

end OAI.NumberTheory.BSD.C11.D
