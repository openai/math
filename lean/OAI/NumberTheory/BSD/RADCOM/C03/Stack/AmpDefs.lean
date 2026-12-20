module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column

/-!
# Amplified bundles and their column charts

An amplification of A over X is the case of `W.total` on
a column frame on X with the same bundle A on each column.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)

def amp {X : W.G.Ob} (p : X.Col) (A : W.C.Ob) : W.C.Ob :=
  W.total p.stack (fun _ => A)

def ampChart (X : W.G.Ob) (A : W.C.Ob) : Chart X.columnShell ℝ where
  D p := W.D (W.amp p A)

end OAI.NumberTheory.BSD.RADCOM.Coh
