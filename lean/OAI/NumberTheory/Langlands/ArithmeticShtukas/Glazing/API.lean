module

public import OAI.NumberTheory.Langlands.BandDef
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.CategoryTheory.Langlands.Form.LensCap

/-!
# Glazing criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing

open CategoryTheory.Langlands

open DG LatticeModifications _root_.CategoryTheory

def Decisive {C : TriCat.{0}} {G : Graph} (P : Price C) (x : G.Rep C) : Prop :=
  ∀ W V : C → ℂ, P.BddCharge W → P.BddCharge V →
    (∀ (a : Form.Ticket G) p q,
      P.bandHigh W p q (a.eval x) = P.bandHigh V p q (a.eval x)) →
    W = V

/-- Stripe tests on all matrix tickets for the full seed graph at
one good price suffice to identify bounded charges on a direct age. -/
class Law : Prop where
  decisive {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {T : Theme I}
    {x : Emission.Years K T} {U : UFrame I} {p s d F m} :
    x.Age U p s d F m →
    ∃ z ∈ F.cone.tube, Decisive
      ((x.venue U .direct F m).P.price z)
      ((x.scene U F m).gen .direct)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glazing
