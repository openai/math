module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.LowSale
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed

/-!
# Freight low sale seam

Issue a fraction across an arrow targeting a dynamic load. The peg and
numerator can be chosen before setting up the loaded tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications PIT Cache.Freight Filter Emission Projector

/-- Core sale comparison. -/
class LowSaleAPI : Prop where
  lowSale [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
    {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
    {P : Projector x y b} {u : P.Band} {p p'} (s : Strip u p p')
    {r : Region x.M} {r' : Region y.M}
    (closed : ∀ᶠ i in x.U.f, ∀ h, (P.scope.foot i h).lens.Closed)
    (issues : ∀ᶠ i in x.U.f, ∀ h, (P.scope.foot i h).lens.Issues (r i) r') :
    LowSale s r r'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
