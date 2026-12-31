module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.Blueprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Issuer

/-!
# Vintage condition for the bare Anvil
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Filter
open scoped Ac

namespace Design

variable {I : Type} {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Theme I}
variable (d : Design)

def vintage (x : Costume.Yearly E S) (w : ∀ i, (x i).View)
    (m : S.Records) (q : I → ℝ) :
    Abacus ((x.years w).machine m) Idle d.line :=
  d.anvil (fun i => ⟨m.tray i, q i⟩) (fun i => (x i).issuer (m i))

class VintageLaw : Prop where
  valid [Serre.Available.{0}]
      {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Theme I}
      {D : Deck U} {x : Costume.Yearly E S} {w} {m : S.Records} {q : I → ℝ}
      (d : Design) :
    E.On → (∀ᶠ i in U.f, (x i).Staffed) →
    (x.years w).Age U (x.buttons w) d.s D d.f m →
    (∀ᶠ i in U.f, q i = (m.scale i).unit (m.mark d.f i)) →
    (d.vintage x w m q).Valid (((x.years w).stage U).bill d.f m) (d.f.window d.f) 1 (.id _) ∧
      (∀ᶠ i in U.f, d.Fits ⟨m.tray i, q i⟩)

end Design
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
