module
public import OAI.NumberTheory.BSD.AG.Rel.Shape
public import OAI.NumberTheory.BSD.C06.Lex.Defs

/-!
# Auxiliary shapes as LexCharts

Central, tiny bridge definition to keep the two dependency trees separate.
Definitionally equal to using `LexChart.empty`, but the abbreviation with
reducible projection to `.sp` helps elaboration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.AuxGeom

abbrev Shape.chart (X : Shape) : LexChart := ⟨X.sp, Empty, Empty.elim⟩

abbrev powChart (ι : Type) : LexChart := (pow ι).chart

end OAI.NumberTheory.BSD.C11.AuxGeom
