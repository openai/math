module

public import OAI.NumberTheory.BSD.RADCOM.C06.Label.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column

/-!
# Column labels

* `S.label`: direct sum of labels, i.e. projector on each measurable set
  formed by direct sum via the stack S.
* `L.column`: specialization to a column frame.
* `L.cols`: specialization to copies.
* `L.Integral`: integrality of all projectors in a chart.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {C : Sheet} [C.Length] [C.Ranked]
variable {α : Type*} [MeasurableSpace α] [Nonempty α]

def Sheet.Stack.label {ι : Type} [Finite ι] (S : C.Stack ι)
    (L : ∀ i, Label (S.part i).End α) : Label S.total.End α :=
  Label.pick (fun J => ∀ i, (L i).Intertwines J (S.inc i))
    (fun _ => inferInstance)

namespace Label

variable {X : C.Ob} (L : Label X.End α)

def column (A : X.Col) : Label A.total.End α :=
  A.stack.label (fun _ => L.rehost _)

def cols (ι : Type) [Finite ι] : Label (X.cols ι).End α :=
  L.column (X.colsCol ι)

def Integral {S : Shell C} (c : Chart S ℝ) (A : S.F) : Prop :=
  ∀ E, c.Integral A A (L.proj E)

end Label
end OAI.NumberTheory.BSD.RADCOM
