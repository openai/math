module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Prize

/-!
# Displaying the determinant construction

We will specify the set of eligible triples (at given parameters,
incl. automorphic data) as the *image* of concrete realizations.
So we bundle parameters and triple (can just use equality of total
displays without explicit transports).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop

universe u

/-- A triple **with** all its parameters. No qualifications here! -/
structure Display where
  F : Type
  [field : Field F]
  [number : NumberField F]
  g : Config F
  B : Base
  T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B
  a : Basic F g.n g.b
  t : Triple.{u} (ZF T.K g.ι) g.n

def display {F : Type} [Field F] [NumberField F] (g : Config F)
    {B : Base} (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) (a : Basic F g.n g.b) (t : Triple.{u} (ZF T.K g.ι) g.n) :
    Display.{u} :=
  ⟨F, g, B, T, a, t⟩

/-- A workshop by eligible triples. -/
def showing (s : Set Display.{u}) : Workshop.{u} where
  makes {_} _ _ g {_} T a t := display g T a t ∈ s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop
