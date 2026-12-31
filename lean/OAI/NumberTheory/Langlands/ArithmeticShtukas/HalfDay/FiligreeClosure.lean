module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Seller
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ConsulateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Tori.FitProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Activation

/-! Seller day provision. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications Filigree _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

theorem seller :
    ∀ᶠ t in season,
      Seller t.W.tree t.d (fun i => t.c.emblem (t.W.tree.scope i)) := by
  let := Tori.fit
  filter_upwards [tendsto_day.eventually Day.envoy, yearReady] with t env ok
  exact Filigree.seller t.W.toPallas (D := t.d)
    (H := fun l => t.c.emblem l) @env ok.treesTrue

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
