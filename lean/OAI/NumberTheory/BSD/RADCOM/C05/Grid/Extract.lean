module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Output
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Tail
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Grid extraction service
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

/-- Positive scores and bounded deficits in good grids at arbitrarily many pairs.
The output may use one further ultrapower; this extension is common across pair counts. -/
class GridExtraction [UPTheory] : Prop where
  extract {k : Kinds} {p : Pairs} {pool} (hp : p.Valid k pool) {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Tensor] [C.Rectangle]
      [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      {Y : PadGrid T C} (hy : Y.Tail k true p.pad) (h : GridInput k p Y) :
    ∃ U : Ultrafilter ℕ, FreeUl U ∧ GridOutput k p (Y.map (UP.diag U C))

end OAI.NumberTheory.BSD.RADCOM.C05
