module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing.API
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad

/-! # Preservation of decisive tests on a padded crop -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
open DG

class LodgeLaw : Prop where
  trim {C : TriCat.{0}} {G H : Graph} {X : G.Rep C} {P : Price C} {u : H.Map G} :
    P.Regular → X.Padded u →
    Glazing.Decisive P X → Glazing.Decisive P (X.pre u)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
