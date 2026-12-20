module
public import OAI.NumberTheory.BSD.Prob.Label
public import OAI.NumberTheory.BSD.C03.Core

/-!
# Integral labels

An integral splitting of a bundle is a splitting of its fiber
that lifts to a splitting in the arithmetic category. Equivalently,
the degree identity for a direct sum holds; we take this as the
definition. A label is integral if all its cells (binary splittings)
are integral.

In particular in the neutral category these are the ordinary
labels on the neutral object.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD
variable {A : AC} {α : Type*} [MeasurableSpace α]

/-- Cell for an integral splitting of the bundle. -/
def Cell.Integral (B : A.Bundle) (c : Cell B.Cut) : Prop :=
  B.deg c.yes + B.deg c.no = B.deg ⊤

theorem Cell.Integral.compl {B : A.Bundle} {c : Cell B.Cut}
    (h : c.Integral B) : cᶜ.Integral B :=
  (add_comm _ _).trans h

@[simp] theorem Cell.integral_compl {B : A.Bundle} {c : Cell B.Cut} :
    cᶜ.Integral B ↔ c.Integral B :=
  ⟨fun h => h.compl, Cell.Integral.compl⟩

/-- Integral label on a bundle. -/
def Label.Integral (B : A.Bundle) (x : Label B.Cut α) : Prop :=
  x.All (Cell.Integral B)

theorem Label.Integral.cell {B : A.Bundle} {x : Label B.Cut α}
    (h : x.Integral B) (s : Set α) : (x.cell s).Integral B :=
  h s

end OAI.NumberTheory.BSD
