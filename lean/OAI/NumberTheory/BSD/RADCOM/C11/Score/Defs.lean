module

public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs

public section

open MeasureTheory

namespace OAI.NumberTheory.BSD.RADCOM.Label

variable {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
variable {α : Type*} [MeasurableSpace α]

structure Scored (L : Label X.End α) (D : Deg C.Cut ℝ) (s : α → ℝ) : Prop where
  measurable : Measurable s
  integrable : Integrable s L.law
  reg (E) : D.Reg (L.cut E)
  eq {E} (h : MeasurableSet E) : D.deg (L.cut E) = ∫ x in E, s x ∂L.law
  bound {U} : D.Reg U → ∀ t, D.score t U ≤ ∫ x, (s x - t)⁺ ∂L.law


/-- A central degree shift along a label. `L.sub U` here is a label on
the object of the subcut, well-behaved by stability. -/
structure Shifted [C.Reg] [Nonempty α] (L : Label X.End α) (D D' : Deg C.Cut ℝ)
    (g : α → ℝ) : Prop where
  measurable : Measurable g
  integrable : Integrable g L.law
  iff (U) : D.Reg U ↔ D'.Reg U
  stable {U} : D.Reg U → L.Stable U
  eq {U} : D.Reg U → D'.deg U = D.deg U + ∫ x, g x ∂(L.sub U).law

end OAI.NumberTheory.BSD.RADCOM.Label
